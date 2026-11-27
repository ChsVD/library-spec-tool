"""Fresh final Stage 2 run. Only the role model transport uses the desktop relay."""
import json, time, sys, os
from pathlib import Path
from uuid import uuid4
from stage2.pipeline import run
from parallel_roles import execute_batch

ROOT = Path(__file__).resolve().parent
os.environ.setdefault("LST_DEPS_ROOT", str(ROOT.parents[2] / "library-spec-tool"))
BASE = ROOT.parent / "openssl-bn-ctx-contract-review"
TARGET = ROOT.parents[1] / "example/openssl/target"
SPEC = ROOT.parent / "openssl-bn-ctx-new-ex-20261120/BN_CTX_new_ex-background.txt"
import subprocess
from stage2.codex_backend import parse_events, classify_failure
def factory(role, ident):
    def model(messages, *, timeout):
        cmd = ["codex.exe","exec","--ephemeral","--skip-git-repo-check","--ignore-user-config","--ignore-rules","--json","--sandbox","read-only","-C","C:/Windows/Temp","--model","gpt-6.2-sol","-c",'model_reasoning_effort="high"',"-c","model_providers.openai.supports_websockets=false","-c",'web_search="disabled"']
        for feature in ("shell_tool","apps","plugins","code_mode","code_mode_host","multi_agent"):
            cmd += ["--disable",feature]
        cmd.append("-")
        prompt="Return exactly one JSON action specified by the enclosed conversation. No native tools. "+json.dumps(messages,ensure_ascii=False)
        packet=json.loads(messages[1]["content"])
        task=packet["task"]
        if len(messages)==2:
            (ROOT/"packets"/(str(time.time_ns())+"-"+task["kind"]+".json")).write_text(messages[1]["content"])
        started=time.monotonic()
        sys.stdout.write(f"{time.strftime('%F %T')} {role} {ident}\n")
        sys.stdout.flush()
        proc=subprocess.run(cmd,input=prompt,text=True,encoding="utf-8",errors="replace",capture_output=True,timeout=timeout)
        if proc.returncode:
            raise RuntimeError(classify_failure(proc.stdout,proc.stderr,proc.returncode))
        events = [json.loads(line) for line in proc.stdout.splitlines() if line.startswith("{")]
        if not any(e.get("type") == "turn.completed" for e in events) or any(e.get("type") == "turn.failed" for e in events):
            raise RuntimeError(classify_failure(proc.stdout,proc.stderr,proc.returncode))
        # Windows CLI emits recoverable websocket retries as error events before HTTP succeeds.
        final = [e["item"]["text"] for e in events if e.get("type")=="item.completed" and e["item"].get("type")=="agent_message"]
        if not final:
            raise RuntimeError("completed turn contained no model reply")
        try:
            reply=json.loads(final[-1]); action=reply.get("tool")
        except (ValueError,AttributeError):
            action="invalid"; reply={}
        with (ROOT/"rounds.jsonl").open("a") as log:
            print(json.dumps({"end":time.time(),"role":role,"function_id":ident,"action":action,"query":{k:v for k,v in reply.items() if k not in ("tool","report")} if isinstance(reply,dict) else {}, "kind":task["kind"],"seconds":time.monotonic()-started}),file=log)
        return final[-1]
    return model
from stage2 import incremental_roles
original_execute = incremental_roles.execute
def timed(task, *args):
    started=time.monotonic()
    result=original_execute(task,*args)
    with (ROOT/"tasks.jsonl").open("a") as log:
        print(json.dumps({"end":time.time(),"kind":task["kind"],"function_id":task["function_id"],
                          "seconds":time.monotonic()-started,"error":result.get("error")}),file=log)
    return result
incremental_roles.execute=timed
from stage2 import pipeline
original_save=pipeline.save
def save_with_summary(path,state):
    original_save(path,state)
    nodes=state["run"]["graph_baseline"]["nodes"]
    summary={"status":state["status"],"model":state["identity"]["model"],"limit":10,
             "stop_reason":state["run"]["stop_reason"],
             "functions":{nodes[k]["name"]:{"status":v["status"],"body_review":(v.get("body_review") or {}).get("status")} for k,v in state["functions"].items()},
             "pending":[[v["kind"],nodes[v["function_id"]]["name"]] for v in state["run"]["pending"].values()],
             "new_edges":[[nodes[v["caller"]]["name"],nodes[v["callee"]]["name"],v["line"]] for v in state["run"]["overlay"].values()]}
    original_save(ROOT/"summary.json",summary)
pipeline.save=save_with_summary
state = run(stage1_result=BASE/"stage1/stage1.json", output=ROOT/"windows-stage2",
    model_factory=factory, model_identity={"backend":"windows-codex-cli","model":"gpt-6.2-sol","reasoning_effort":"high"},
    background=[TARGET/"README.md",TARGET/"doc/man3/BN_cmp.pod",TARGET/"doc/man3/BN_num_bytes.pod",BASE/"standards/builtin-references.md"],
    top_level_spec=[SPEC],contract_store_root=ROOT/"contracts",max_chars=140000,timeout=1800,
    stop_after_functions=10,resume="--resume" in sys.argv,execute_batch=execute_batch)
print(state["status"],state["run"]["stop_reason"],len(state["functions"]),flush=True)
(ROOT/"done").write_text(state["status"])
