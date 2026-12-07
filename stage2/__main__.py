"""Generate Chinese function contracts from a pinned stage-one snapshot."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from .pipeline import run


def codex_factory(model, effort, cli, *, allow_delegation=False, on_metrics=None):
    executable = shutil.which(cli)
    if not executable:
        raise ValueError(f"Codex CLI does not exist: {cli}")

    def factory(role, ident):
        def model_request(messages, *, timeout):
            command = [executable, "exec", "--ephemeral", "--skip-git-repo-check",
                       "--ignore-user-config", "--ignore-rules", "--json", "--sandbox", "read-only",
                       "--model", model, "-c", f"model_reasoning_effort={json.dumps(effort)}",
                       "-c", "model_providers.openai.supports_websockets=false", "-c", 'web_search="disabled"']
            delegate = allow_delegation and role in {"write", "review"}
            command += ["--enable" if delegate else "--disable", "multi_agent"]
            for feature in ("shell_tool", "apps", "plugins", "code_mode", "code_mode_host"):
                command += ["--disable", feature]
            guidance = ("Optional subagents may use the supplied materials; the main role returns one JSON action."
                        if delegate else "Use only the supplied text tools.")
            prompt = (f"Return one JSON action for the supplied conversation. {guidance}\n"
                      + json.dumps(messages, ensure_ascii=False))
            with TemporaryDirectory(prefix="stage2-next-codex-") as work:
                work_arg = "C:/Windows/Temp" if executable.lower().endswith(".exe") and os.name != "nt" else work
                with subprocess.Popen([*command, "-C", work_arg, "-"], cwd=work, stdin=subprocess.PIPE,
                                      stdout=subprocess.PIPE, stderr=subprocess.PIPE, encoding="utf-8",
                                      errors="replace") as process:
                    try:
                        output, _ = process.communicate(prompt, timeout=timeout)
                    except BaseException:
                        process.kill()
                        process.communicate()
                        raise
            events = []
            for line in output.splitlines():
                if line.startswith("{"):
                    try:
                        events.append(json.loads(line))
                    except ValueError:
                        continue
            if on_metrics:
                on_metrics(role, ident, events)
            if (process.returncode or not any(e.get("type") == "turn.completed" for e in events)
                    or any(e.get("type") == "turn.failed" for e in events)):
                raise RuntimeError(f"Codex did not complete the {role} task; check CLI login and model access")
            replies = [e["item"]["text"] for e in events if e.get("type") == "item.completed"
                       and e.get("item", {}).get("type") == "agent_message"]
            if not replies:
                raise RuntimeError("Codex did not return a JSON message")
            return replies[-1]
        return model_request
    return factory


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage1", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--background", action="append", default=[])
    parser.add_argument("--top-level-spec", action="append", default=[])
    parser.add_argument("--reuse-contracts", type=Path)
    parser.add_argument("--contract-store", type=Path)
    parser.add_argument("--stop-after-functions", type=int)
    parser.add_argument("--workers", type=int, default=3)
    parser.add_argument("--first-draft-seconds", type=float, default=720)
    parser.add_argument("--timeout", type=float, default=1800)
    parser.add_argument("--context-chars", type=int, default=None, help=argparse.SUPPRESS)
    parser.add_argument("--max-revisions", type=int, default=1)
    parser.add_argument("--model", default="gpt-6.2-sol")
    parser.add_argument("--reasoning-effort", default="high")
    parser.add_argument("--codex-cli", default="codex")
    start = parser.add_mutually_exclusive_group()
    start.add_argument("--resume", action="store_true")
    start.add_argument("--from-frozen", type=Path, metavar="STAGE2_JSON",
                       help="start again at writing using a previously frozen graph")
    arguments = parser.parse_args(argv)
    try:
        state = run(stage1_result=arguments.stage1, output=arguments.output, background=arguments.background,
                    top_level_spec=arguments.top_level_spec, reuse_contracts=arguments.reuse_contracts,
                    contract_store_root=arguments.contract_store, stop_after_functions=arguments.stop_after_functions,
                    workers=arguments.workers, first_draft_seconds=arguments.first_draft_seconds,
                    timeout=arguments.timeout, max_chars=arguments.context_chars, max_revisions=arguments.max_revisions,
                    model_factory=codex_factory(arguments.model, arguments.reasoning_effort, arguments.codex_cli),
                    model_identity={"backend": arguments.codex_cli, "model": arguments.model,
                                    "reasoning_effort": arguments.reasoning_effort}, resume=arguments.resume,
                    from_frozen=arguments.from_frozen)
    except KeyboardInterrupt:
        parser.exit(130, "stage2 interrupted; reuse the same inputs with --resume\n")
    except (KeyError, OSError, RuntimeError, TypeError, ValueError) as exc:
        parser.exit(1, f"stage2: {exc}\n")
    print(json.dumps({"status": state["status"], "functions": len(state["functions"]),
                      "stop_reason": state["run"]["stop_reason"]}))
    return 0 if state["status"] == "completed" else 2


if __name__ == "__main__":
    raise SystemExit(main())
