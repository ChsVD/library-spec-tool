"""Generate natural-language contracts from a v2 stage-one run."""
import argparse
import json
from pathlib import Path

from .codex_backend import CodexModel, model_preferences
from .pipeline import run
from .contract_store import DEFAULT_ROOT


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage1", required=True, help="stage1.json")
    parser.add_argument("--output", required=True)
    parser.add_argument("--reuse-contracts", help="JSON mapping of reuse function IDs to contract intervals")
    parser.add_argument("--background", action="append", default=[], help="repeatable path to supporting materials")
    parser.add_argument("--top-level-spec", action="append", default=[], help="repeatable path to explicit requirements")
    parser.add_argument("--contract-store", default=DEFAULT_ROOT, help="shared builtin contracts directory")
    parser.add_argument("--model")
    parser.add_argument("--reasoning-effort", choices=["low", "medium", "high", "xhigh", "max"])
    parser.add_argument("--timeout", type=float, default=600, help="seconds per model exchange")
    parser.add_argument("--context-chars", type=int, default=100_000)
    parser.add_argument("--max-revisions", type=int, default=1,
                        help="maximum additional writes per function after the initial review")
    parser.add_argument("--stop-after-functions", type=int,
                        help="cap the total number of admitted functions across resumes; finish their pending repairs and comparisons")
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--import-checkpoint", help="import version 2 into a new run directory")
    args = parser.parse_args(argv)
    try:
        preferences = (model_preferences(Path.home() / ".codex")
                       if args.model is None or args.reasoning_effort is None else {})
        model = args.model or preferences.get("model")
        effort = args.reasoning_effort or preferences.get("model_reasoning_effort")
        # Initialize lazily so a completed run can be read without model access.
        state = run(
            stage1_result=args.stage1, output=args.output, reuse_contracts=args.reuse_contracts,
            background=args.background, top_level_spec=args.top_level_spec, contract_store_root=args.contract_store,
            resume=args.resume, import_checkpoint=args.import_checkpoint, timeout=args.timeout,
            max_chars=args.context_chars, max_revisions=args.max_revisions,
            stop_after_functions=args.stop_after_functions,
            model_factory=lambda *_: CodexModel(model, reasoning_effort=effort),
            model_identity={"backend": "codex", "model": model, "reasoning_effort": effort},
        )
    except KeyboardInterrupt:
        parser.exit(130, "stage2 interrupted; resume with the same run directory and inputs\n")
    except (KeyError, TypeError, ValueError, OSError, RuntimeError) as exc:
        parser.exit(1, f"stage2: {exc}\n")
    print(json.dumps({"status": state["status"], "functions": len(state["functions"]),
                      "contract_changes": state["contract_changes"]}))
    return 2 if state["status"] == "partial" else 0


if __name__ == "__main__":
    raise SystemExit(main())
