"""Run component-level writing and review from a frozen graph."""
import argparse
import json
from pathlib import Path
import sys

from stage2.__main__ import codex_factory
from .pipeline import run


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage1", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    start = parser.add_mutually_exclusive_group(required=True)
    start.add_argument("--from-frozen", type=Path)
    start.add_argument("--resume", action="store_true")
    parser.add_argument("--top-level-spec", action="append", default=[])
    parser.add_argument("--background", action="append", default=[])
    parser.add_argument("--reuse-contracts", type=Path)
    parser.add_argument("--contract-store", type=Path)
    parser.add_argument("--model", default="gpt-6.1-sol")
    parser.add_argument("--reasoning-effort", default="high")
    parser.add_argument("--codex-cli", default="codex")
    parser.add_argument("--first-draft-seconds", type=float, default=720)
    parser.add_argument("--timeout", type=float, default=1800)
    parser.add_argument("--max-revisions", type=int, default=1)
    parser.add_argument("--no-subagents", action="store_true")
    args = parser.parse_args(argv)

    def metrics(role, ident, events):
        # Delegation events are separate from the count of main-role requests.
        observed = [event["item"] for event in events if event.get("type") == "item.completed"
                    and event.get("item", {}).get("type") == "collab_tool_call"]
        summary = {"role": role, "component_id": ident,
                   "collaboration": [{key: item.get(key) for key in ("tool", "status", "receiver_thread_ids")}
                                     for item in observed],
                   "completions": [event.get("usage") for event in events if event.get("type") == "turn.completed"]}
        print(json.dumps(summary, ensure_ascii=False), file=sys.stderr, flush=True)

    try:
        state = run(stage1_result=args.stage1, output=args.output, from_frozen=args.from_frozen,
                    resume=args.resume, top_level_spec=args.top_level_spec, background=args.background,
                    reuse_contracts=args.reuse_contracts, contract_store_root=args.contract_store,
                    model_factory=codex_factory(args.model, args.reasoning_effort, args.codex_cli,
                                                allow_delegation=not args.no_subagents, on_metrics=metrics),
                    model_identity={"model": args.model, "effort": args.reasoning_effort,
                                    "cli": args.codex_cli, "delegate": not args.no_subagents},
                    max_revisions=args.max_revisions, first_draft_seconds=args.first_draft_seconds,
                    timeout=args.timeout)
    except KeyboardInterrupt:
        parser.exit(130, "interrupted; continue from the last saved step with --resume\n")
    except (OSError, ValueError, RuntimeError) as exc:
        parser.exit(1, f"stage2_component: {exc}\n")
    print(json.dumps({"phase": state["run"]["phase"], "components": len(state["components"])}))
    return 0 if state["run"]["phase"] == "done" else 2


if __name__ == "__main__":
    raise SystemExit(main())
