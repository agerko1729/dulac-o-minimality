"""Six tests of the statement comparison. Run after check_methods.py."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from check_methods import anc, out, project, build_env, configure_tools, FLAGS

edits = [
    ("GlobalQuestion","GlobalSections.Spherical",
     "sphere sphere (fromChart (n i))",r"sphere (sphere \ {pole (n i)}) (fromChart (n i))"),
    ("SquareStatement","Square.Claim","∀ δ > (0:ℝ)","∃ δ > (0:ℝ)"),
    ("CubicQuestion","Cubic.hit","Segment X (outlet '' Ioo 0 δ)ᶜ","Segment X univ"),
    ("AlgebraicQuestion","AlgebraicSections.Spherical",
     "n i ∈ sphere ∧ Orders.Defined Orders.pure (W i) ∧", "n i ∈ sphere ∧"),
    ("PuiseuxDescentQuestion","Puiseux.Steps","measure t j < measure s d","measure t j ≤ measure s d"),
    ("StrataQuestion","Strata.Claims","Partition J sphere ∧ Incident J ∧", "Partition J sphere ∧"),
]
def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--dulac",type=Path,help="prebuilt offline Dulac checkout")
    args=ap.parse_args()
    configure_tools()
    os.environ.pop("LEAN_PATH",None)
    env=build_env(args)
    paths = [Path(p).resolve() for p in env["LEAN_PATH"].split(os.pathsep) if p]
    paths = [p for p in paths if not any((p/n).exists()
             for n in ("Speissegger","DulacOmin","Hilbert16","Dulac","JordanPick","Wilkie"))]
    solo=out/"statement"
    paths=[solo,project/".lake/isolated/lib/lean",*paths]
    def test_env(work):
        return {**env,"LEAN_PATH":os.pathsep.join(map(str,[work,*paths]))}
    dest=out/"controls"
    dest.mkdir(exist_ok=True)
    inputs=[solo/"export.ndjson",dest/"unchanged.ndjson"]
    names=["Speissegger."+e[1] for e in edits]
    with inputs[1].open("wb") as stream:
        subprocess.run(["leanexport","MethodsClaims","--",*names],env=test_env(solo),
                       cwd=solo,stdout=stream,check=True)
    for (module,short,old,new),name in zip(edits,names):
        folder=dest/module
        folder.mkdir(exist_ok=True)
        src=module+".lean"
        s=(anc/src).read_text(encoding="utf-8")
        if s.count(old)!=(2 if module=="GlobalQuestion" else 1):
            raise ValueError("Unexpected source for "+name)
        (folder/src).write_text(s.replace(old,new),encoding="utf-8")
        print("Testing modified",short,flush=True)
        run=dict(env=test_env(folder),cwd=folder,check=True)
        subprocess.run(["lean",*FLAGS,"-o",module+".olean",src],**run)
        inputs.append(folder/"changed.ndjson")
        with inputs[-1].open("wb") as stream:
            subprocess.run(["leanexport",module,"--",name],stdout=stream,**run)
    env.pop("LEAN_PATH",None)
    subprocess.run(["lean","--run",str(anc/"MethodsControl.lean"),*map(str,inputs)],
                   env=env,cwd=anc,check=True)
    print("All six controls passed.",flush=True)

if __name__=="__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
