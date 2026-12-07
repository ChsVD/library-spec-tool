"""Open a frozen graph and run the component writer, reviewer and reverse pass."""
import fcntl
import json
import math
import os
from pathlib import Path
import signal
from tempfile import NamedTemporaryFile
import threading

from stage1.result import read_stage1
from stage2.builtins import BuiltinContracts, DEFAULT_ROOT
from stage2.exchange import ExchangeFailure
from stage2.graph import WorkGraph
from stage2.inputs import Materials, digest
from stage2.result import read_checkpoint


def save(path, state):
    with NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent, delete=False) as stream:
        temporary = Path(stream.name)
        try:
            json.dump(state, stream, ensure_ascii=False, indent=2)
            stream.write("\n")
            stream.flush()
            os.fsync(stream.fileno())
            os.replace(temporary, path)
        finally:
            temporary.unlink(missing_ok=True)


def run(*, stage1_result, output, model_factory, from_frozen=None, resume=False,
        top_level_spec=(), background=(), reuse_contracts=None, contract_store_root=None,
        timeout=1800, first_draft_seconds=720, max_revisions=1, model_identity=None):
    if resume == (from_frozen is not None):
        raise ValueError("choose either --from-frozen CHECKPOINT or --resume")
    if (not math.isfinite(timeout) or timeout <= 0 or not math.isfinite(first_draft_seconds)
            or first_draft_seconds <= 0 or max_revisions < 0):
        raise ValueError("invalid component task limits")
    source = Path(stage1_result).resolve(strict=True)
    directory = Path(output).resolve()
    if directory.is_relative_to(source.parent):
        raise ValueError("output must be outside the snapshot directory")
    if not resume:
        directory.mkdir(parents=True, exist_ok=True)
    path = directory / "stage2.json"
    lock = os.open(directory, os.O_RDONLY | os.O_DIRECTORY)
    previous = None
    def interrupt(*_):
        raise KeyboardInterrupt()
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        if resume:
            state = json.loads(path.read_text(encoding="utf-8"))
            if state.get("implementation") != "stage2_component" or state.get("schema_version") != 1:
                raise ValueError("expected a component checkpoint")
            frozen = Path(state["frozen_source"])
        else:
            if any(directory.iterdir()):
                raise ValueError("new output directory must be empty")
            frozen = Path(from_frozen).resolve(strict=True)
        old, fingerprint = read_checkpoint(frozen)
        if old.get("implementation") != "stage2" or not old["run"].get("graph_sha256"):
            raise ValueError("expected a frozen stage-two graph")
        baseline, stage1_hash = read_stage1(source, expected_sha256=old["identity"]["stage1_sha256"])
        materials = Materials(source, baseline, directory, background, top_level_spec, reuse_contracts)
        store_path = Path(contract_store_root or DEFAULT_ROOT).resolve()
        identity = {"stage1_sha256": stage1_hash, "materials_sha256": digest(materials.digests),
                    "reuse_contracts": materials.contracts, "contract_store": str(store_path),
                    "model": model_identity, "timeout": timeout, "max_revisions": max_revisions,
                    "first_draft_seconds": first_draft_seconds}
        if old["identity"]["materials_sha256"] != identity["materials_sha256"]:
            raise ValueError("supply the same top-level, background and snapshot materials as the frozen run")
        graph = WorkGraph.from_records(baseline, materials, old["records"])
        graph.check_frozen(old["run"])
        admitted = set(old["records"])
        components = {}
        for cid, members in graph.groups.items():
            if admitted.intersection(members):
                if not admitted.issuperset(members):
                    raise ValueError(f"source scope contains only part of {cid}")
                components[cid] = {"members": list(members)}
        if not components or any("discovery" not in row for row in old["records"].values()):
            raise ValueError("incomplete frozen discovery results")
        if resume:
            if state["frozen_sha256"] != fingerprint or state["identity"] != identity:
                raise ValueError("checkpoint inputs differ")
        else:
            state = {"schema_version": 1, "implementation": "stage2_component",
                     "identity": identity, "stage1_result": str(source),
                     "frozen_source": str(frozen), "frozen_sha256": fingerprint,
                     "graph_sha256": old["run"]["graph_sha256"], "components": components,
                     "run": {"phase": "writing", "events": []}}
            save(path, state)
        if threading.current_thread() is threading.main_thread():
            previous = signal.signal(signal.SIGTERM, interrupt)
        from .schedule import run_forward
        from .result import reflect
        checkpoint = lambda: save(path, state)
        if resume and state["run"].pop("resume_phase", None) == "reflecting":
            state["run"]["phase"] = "reflecting"
        if state["run"]["phase"] not in ("done", "reflecting"):
            run_forward(state, graph, materials, BuiltinContracts(store_path), model_factory,
                        timeout=timeout, first_draft_seconds=first_draft_seconds,
                        max_revisions=max_revisions, checkpoint=checkpoint)
        if state["run"]["phase"] == "reflecting":
            try:
                reflect(state, graph, materials, model_factory, timeout=timeout, on_checkpoint=checkpoint)
            except ExchangeFailure as exc:
                state["run"].update(phase="paused", resume_phase="reflecting", stop_reason=exc.kind)
                state["run"]["events"].append({"role": "reverse", "error": str(exc), "kind": exc.kind})
            else:
                state["run"].update(phase="done", stop_reason="completed")

        checkpoint()
        return state
    finally:
        if previous is not None:
            signal.signal(signal.SIGTERM, previous)
        os.close(lock)
