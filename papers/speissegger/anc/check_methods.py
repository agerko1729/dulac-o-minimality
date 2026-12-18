"""Replay the combined formal results of the paper and Appendix B.

Use from the lean directory of the restored project. See README.txt.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

anc = Path(__file__).resolve().parent
project = Path.cwd()
if not (project / "Speissegger" / "Statement.lean").is_file():
    raise SystemExit("Run check_methods.py from the extracted lean directory.")
sys.path.insert(0, str(project))
from build_local import dependencies, FLAGS
from compare_statements import block_targets, compare_with_lake, standalone
from inspect_export import inspect
from replay import configure_tools, check_file, SWITCHES

extra_pairs = {
    "Paper.verified": "Paper.Claims",
    "Paper.leading_log": "Paper.LeadingLog",
    "Square.verified": "Square.Claim",
    "Cubic.verified": "Cubic.Claims",
    "Leaf.verified": "Leaf.Claims",
    "LeafChart.verified": "LeafChart.Claims",
    "Appendix.bounded": "Bounds.Claim",
    "Appendix.common": "Appendix.Common",
    "Appendix.verified": "Appendix.Claims",
    "LeafGate.verified": "LeafGate.Claims",
    "PathMatch.verified": "PathMatch.Claim",
}
pairs = json.loads((project / "final-pairs.json").read_text(encoding="utf-8"))
pairs.update({"Speissegger."+p:"Speissegger."+s for p,s in extra_pairs.items()})
targets = (project/"final-targets.txt").read_text(encoding="utf-8").split()
targets += ["Speissegger."+p for p in extra_pairs]
targets += ["Speissegger."+p for p in [
    "Analytic.covered", "Analytic.analytic_square_pull", "Sphere.Intrinsic.extended",
    "Paper.rays", "Saddle.families", "Extra.families", "GlobalSections.polynomial",
    "GlobalSections.families", "GlobalSections.graph_unmasked", "Fixed.verified",
    "Bounds.of_families"]]
targets = list(dict.fromkeys(targets))
prefix = block_targets(list(dict.fromkeys(pairs.values())))+[
    "Speissegger.Paper.in_coordinates", "Speissegger.Paper.of_statement",
    "Speissegger.Appendix.original", "Speissegger.Appendix.to_statement",
    "Speissegger.Appendix.to_paper"]
method_pairs = {
    "Puiseux.arithmetic": "Puiseux.Arithmetic",
    "Puiseux.steps": "Puiseux.Steps",
    "Puiseux.reduction": "Puiseux.Reduction",
    "Puiseux.standalone": "Puiseux.Standalone",
    "Strata.verified": "Strata.Claims",
    "Methods.common": "Methods.Common",
    "Methods.verified": "Methods.Claims",
}
method_pairs = {"Speissegger."+n:"Speissegger."+s for n,s in method_pairs.items()}
pairs.update(method_pairs)
prefix += list(method_pairs.values()) + ["Speissegger.Methods."+n for n in
                                          ["original","to_common","to_appendix","to_paper"]]
# Export this group first. Used constants must have names in the stream
# by the time the last declaration of the group is written.
independent = ["Speissegger.Puiseux."+n for n in
    ["arithmetic","steps","reduction","fixed_covered","fixed_partition",
     "fixed_coverage","fixed","standalone"]]
targets = list(dict.fromkeys(independent + targets + list(method_pairs) +
                             ["Speissegger.AlgebraicSections.polynomial"]))
out = project / ".lake" / "methods"

without = ["Speissegger."+n for n in [
    "main","Paper.verified","Fixed.verified","Fixed.of_given","InitialValue.endpoint_graph",
    "InitialValue.families","COne.monotone_passages","COne.monotone_family",
    "Subanalytic.Phase.coverage","Analytic.covered","Analytic.compact_coverage",
    "Analytic.analytic_square_pull","Singular.cover","Singular.resolve_order",
    "Descent.resolve_order","Descent.regular","Prepare.Scale.compare",
    "Prepare.Bounded.factor","Prepare.Factor.derivative","Prepare.one_variable",
    "Prepare.two_variable","Subanalytic.Approx.resolve_order"]]

def check_puiseux(p):
    """The excluded results may occur later in the other proofs."""
    names = {0:()}
    excluded = {tuple(n.split(".")) for n in without}
    todo = {tuple(n.split(".")) for n in independent}
    with p.open("rb") as f:
        for line in f:
            if line.startswith(b'{"in":'):
                o = json.loads(line)
                e = o["str"] if "str" in o else o["num"]
                s = (*names[e["pre"]], e.get("str",e.get("i")))
                if s in excluded:
                    raise ValueError("Unexpected Puiseux dependency "+ ".".join(s))
                names[o["in"]] = s
            elif line.startswith(b'{"thm":'):
                todo.discard(names[json.loads(line)["thm"]["name"]])
                if not todo:
                    print("Puiseux block ends at byte",f.tell(),
                          "with no names from the exclusion list",flush=True)
                    return
    raise ValueError("Incomplete Puiseux block")


def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()

def modules(root, isolated):
    """Topological order restricted to the flat ancillary Lean modules."""
    done = {}
    visiting = set()
    def visit(name):
        if name in done:
            return
        if name in visiting or not re.fullmatch("[A-Z][A-Za-z0-9]*",name):
            raise ValueError("Unexpected import or import cycle at "+name)
        src = anc/(name+".lean")
        visiting.add(name)
        for row in src.read_text(encoding="utf-8").splitlines():
            m = re.match(r"^(?:(?:public|meta) )*import (.+)",row)
            if not m:
                continue
            for dep in m[1].split():
                if dep.startswith(("Speissegger.","Mathlib.")):
                    continue
                if not isolated and (dep=="Speissegger" or dep.startswith(("DulacOmin.","Hilbert16.","Dulac.","JordanPick."))):
                    continue
                visit(dep)
        visiting.remove(name)
        done[name] = src
    visit(root)
    return done

def compile_block(tag,env):
    path = out/tag
    path.mkdir(exist_ok=True)
    solo = tag=="statement"
    module = "MethodsClaims" if solo else "MethodsProof"
    env = env.copy()
    p = [Path(x).resolve() for x in env["LEAN_PATH"].split(os.pathsep) if x]
    env["LEAN_PATH"] = os.pathsep.join(str(x) for x in [path,*p])
    mods=modules(module,solo)
    for name,src in mods.items():
        print("Building",tag,name,flush=True)
        shutil.copyfile(src,path/src.name)
        subprocess.run(["lean",*FLAGS,"-o",name+".olean",src.name],
                       cwd=path,env=env,check=True)
    print("Compiled",len(mods),"ancillary modules for",tag,flush=True)
    return path,env,module

def export(tag,env):
    path,env,module=compile_block(tag,env)
    p=path/"export.partial"
    args = prefix + (targets if tag=="proof" else [])
    print("Exporting",tag,flush=True)
    with p.open("wb") as f:
        subprocess.run(["leanexport",module,"--",*args],env=env,
                       cwd=path,stdout=f,check=True)
    final=path/"export.ndjson"
    p.replace(final)
    print(tag,final.stat().st_size,"bytes, SHA-256",digest(final),flush=True)

def match(q,p):
    size = q.stat().st_size
    if size < 1024:
        raise ValueError("Empty statement export")
    with q.open("rb") as f, p.open("rb") as g:
        while data := f.read(1<<20):
            if data != g.read(len(data)):
                raise ValueError("Statement export differs from the proof")
    print("Identical prefix",size,digest(q),flush=True)
    ref = project.parent/"checks"/"certificate.json"
    if ref.exists():
        data = json.loads(ref.read_text(encoding="utf-8"))
        with q.open("rb") as f:
            h=hashlib.sha256(f.read(data["statement_bytes"])).hexdigest()
        print("Original statement prefix",h,flush=True)
        if h!=data["statement_sha256"]:
            print("Byte layout differs from the original build. Comparing both fresh exports.")
    check_puiseux(p)
    inspect(p,targets,pairs)
    types,names = out/"pairs.json",out/"targets.txt"
    types.write_text(json.dumps(pairs),encoding="utf-8")
    names.write_text("\n".join(targets),encoding="utf-8")
    compare_with_lake(q,p,types,names)

def build_env(args):
    if args.dulac:
        paths = [project/".lake/fresh/lib/lean",*dependencies(args.dulac.resolve())]
        os.environ["LEAN_PATH"] = os.pathsep.join(map(str,paths))
    else:
        cmd = ["lake","env",sys.executable,"-c",
               "import os,json;print(json.dumps(os.environ['LEAN_PATH']))"]
        os.environ["LEAN_PATH"] = json.loads(subprocess.check_output(cmd))
    return dict(os.environ)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--dulac",type=Path,help="prebuilt offline Dulac checkout")
    ap.add_argument("--stage",choices=["statement","proof","compare","kernels"],
                    help="run one stage only, using saved outputs from earlier stages")
    ap.add_argument("--all-checkers",action="store_true",help="replay proof in all six modes")
    args=ap.parse_args()
    os.environ.pop("LEAN_PATH",None)
    os.environ.setdefault("LEAN_NUM_THREADS","2")
    configure_tools()
    out.mkdir(parents=True,exist_ok=True)
    if args.stage in (None,"statement","proof"):
        env=build_env(args)
        if args.stage!="proof":
            iso=standalone(False,"Speissegger.Challenges")
            export("statement",iso)
        if args.stage!="statement":
            export("proof",env)
        os.environ.pop("LEAN_PATH",None)
    q,p=(out/tag/"export.ndjson" for tag in ["statement","proof"])
    if args.stage in (None,"compare"):
        match(q,p)
    if args.stage in (None,"kernels"):
        check_file(q,["leanchecker"],out,"statement")
        check_file(p,list(SWITCHES) if args.all_checkers else ["con-ron","leanchecker"],
                   out,"proof")
    if args.stage:
        print("Stage passed",args.stage,flush=True)
    else:
        print("All requested checks passed.",flush=True)

if __name__=="__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
