"""Check the joint Lean proposition accompanying Theorems A-C.

Run from the restored lean/ project after building it. See README.txt.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

anc = Path(__file__).resolve().parent
project = Path.cwd()
if not (project / "Speissegger" / "Statement.lean").is_file():
    raise SystemExit("Run this script from the extracted lean directory.")
sys.path.insert(0, str(project))
from build_local import dependencies, FLAGS
from compare_statements import block_targets, compare_with_lake, standalone
from inspect_export import inspect
from replay import configure_tools, check_file

pairs = {
    "Speissegger.main": "Speissegger.Statement",
    "Speissegger.Paper.verified": "Speissegger.Paper.Claims",
}
prefix = block_targets(list(pairs.values())) + [
    "Speissegger.Paper.in_coordinates", "Speissegger.Paper.of_statement"
]

def export(directory, env, full):
    directory.mkdir()
    env = env.copy()
    paths = [Path(p).resolve() for p in env["LEAN_PATH"].split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [directory, *paths])
    modules = ["PaperClaims", "PaperProof"] if full else ["PaperClaims"]
    for name in modules:
        shutil.copyfile(anc / (name + ".lean"), directory / (name + ".lean"))
        subprocess.run(["lean", *FLAGS, "-o", name + ".olean", name + ".lean"],
                       cwd=directory, env=env, check=True)
    path = directory / "export.ndjson"
    targets = prefix + (list(pairs) if full else [])
    with path.open("wb") as stream:
        subprocess.run(["leanexport", modules[-1], "--", *targets], cwd=directory,
                       env=env, stdout=stream, check=True)
    return path

def compare(q, p, out):
    h = hashlib.sha256()
    with q.open("rb") as a, p.open("rb") as b:
        while chunk := a.read(1 << 20):
            if chunk != b.read(len(chunk)):
                raise ValueError("The independent statement export differs from the proof.")
            h.update(chunk)
    if q.stat().st_size < 1024:
        raise ValueError("Incomplete statement export.")
    print("Identical prefix", q.stat().st_size, h.hexdigest(), flush=True)
    inspect(p, list(pairs), pairs)
    types = out / "pairs.json"
    names = out / "targets.txt"
    types.write_text(json.dumps(pairs), encoding="utf-8")
    names.write_text("\n".join(pairs), encoding="utf-8")
    compare_with_lake(q, p, types, names)
    check_file(q, ["leanchecker"], out, "statement")
    check_file(p, ["con-ron"], out, "proof")
    print("Both closed theorem types and all requested checks passed.", flush=True)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--dulac", type=Path, help="prebuilt offline Dulac checkout")
    args = ap.parse_args()
    os.environ.pop("LEAN_PATH", None)
    configure_tools()
    if args.dulac:
        paths = [project / ".lake/fresh/lib/lean", *dependencies(args.dulac.resolve())]
        os.environ["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    else:
        cmd = ["lake", "env", sys.executable, "-c",
               "import os,json;print(json.dumps(os.environ['LEAN_PATH']))"]
        os.environ["LEAN_PATH"] = json.loads(subprocess.check_output(cmd))
    env = dict(os.environ)
    iso = standalone(False, "Speissegger.Challenges")
    os.environ.pop("LEAN_PATH")
    out = Path(tempfile.mkdtemp(prefix="paper-", dir=project / ".lake"))
    print("Writing new exports and logs to", out, flush=True)
    q = export(out / "statement", iso, False)
    p = export(out / "proof", env, True)
    compare(q, p, out)

if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
