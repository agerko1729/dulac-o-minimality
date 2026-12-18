"""Test Lake's recursive definition comparison on two isolated mutations.
Run 'lake env python CrossCheck/controls.py' from the project root.
No proof is built or mutated. No modified source or module enters LEAN_PATH
for the verification run. The control run can finish before the main build.
"""
import hashlib, json, os, shutil, subprocess
from tempfile import TemporaryDirectory
from pathlib import Path

def sha(p):
    d=hashlib.sha256()
    with open(p, 'rb') as f:
        while b:=f.read(2**20):
            d.update(b)
    return d.hexdigest()

def main():
    here=Path(__file__).resolve().parent
    src=here/'Challenge.lean'
    raw=src.read_text('utf-8')
    deps=Path(".lake/packages").resolve()
    paths=[Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    paths=[p for p in paths if p.is_relative_to(deps)]
    if not paths: raise ValueError("Run in lake env with the pinned dependencies")
    base=dict(os.environ)
    for key in ["LEAN_PATH","LEAN_SRC_PATH"]: base.pop(key,None)
    base["LEAN_ABORT_ON_PANIC"]="1"
    variants={"unchanged":raw,
              "shift":raw.replace("Ψ 1 = 2","Ψ 1 = 1"),
              "cube":raw.replace("| .restricted f _, v => (Icc (-1) 1).indicator f v",
                                  "| .restricted _ _, _ => 0")}
    if len(set(variants.values()))!=3: raise ValueError("Mutation not applied")
    out=Path(".lake/controls").resolve()
    out.mkdir(exist_ok=True)
    results=out/"controls.json"
    results.unlink(missing_ok=True)
    report={"original_source":sha(src), "checker_sha256":sha(here/"Control.lean"),
            "driver_sha256":sha(Path(__file__)), "modules":{}}
    with TemporaryDirectory(dir=out) as tmp:
        exports=[]
        for name,content in variants.items():
            wd=Path(tmp)/name
            wd.mkdir()
            f=wd/"Challenge.lean"; f.write_bytes(content.encode("utf-8"))
            env=dict(base,LEAN_PATH=os.pathsep.join(map(str,[wd,*paths])))
            print("Compiling and exporting",name,flush=True)
            subprocess.run(["lean","-o","Challenge.olean",f.name],env=env,cwd=wd,check=True)
            dst=wd/"declarations.ndjson"
            with dst.open("wb") as fd:
                subprocess.run(["leanexport","Challenge","--","KneserChallenge.Statement"],
                               env=env,cwd=wd,stdout=fd,check=True)
            report["modules"][name]={"source_sha256":sha(f),"export_sha256":sha(dst)}
            exports.append(str(dst))
        cmd=["lean","--run",str(here/"Control.lean"),*exports]
        output=subprocess.check_output(cmd,cwd=here,env=base,encoding="utf-8")
        print(output,flush=True)
    lines=output.strip().splitlines()
    if not (len(lines)==5 and lines[0]=="Accepted the unmodified challenge." and
            all("Const does not match" in line for line in lines[1:]) and
            "Coordinate" in lines[2] and "expansion" in lines[4]):
        raise RuntimeError("Unexpected results, inspect the log")
    report["comparator_messages"]=lines
    if sha(src)!=report["original_source"]: raise RuntimeError("Challenge changed")
    results.write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    print("Passed both negative controls.",flush=True)

if __name__=="__main__":
    main()
