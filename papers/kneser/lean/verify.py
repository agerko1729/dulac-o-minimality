"""Independently rebuild the statement modules and replay the proof.

Run after lake build as: lake env python verify.py
Alternatively, use --workspace after python build.py on this workspace.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

ROOT = Path(__file__).resolve().parent
PIN = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
ALLOWED = ["propext", "Classical.choice", "Quot.sound"]
PRIMITIVES = """
Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList
Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam
semiOutParam outParam propext Classical.choice Quot.sound Quot Quot.mk
Quot.lift Quot.ind
""".split()
PAIRS = {
    "Short.Kneser.map_exists": "Short.Kneser.MapExists",
    "Short.Kneser.map_unique": "Short.Kneser.MapUnique",
    "Short.Kneser.realization": "Short.Kneser.Realization",
    "Short.Kneser.tetration_oMinimal": "Short.Kneser.Preservation",
    "Short.Kneser.graph_oMinimal": "Short.Kneser.GraphPreservation",
    "Short.analytic_abel_oMinimal": "Short.AbelTheorem",
    "Short.real_tetration_oMinimal": "Short.RealTetrationTheorem",
    "Short.Full.real_tetration_oMinimal": "Short.Full.RealTheorem",
    "Short.Full.kneser_oMinimal": "Short.Full.KneserTheorem",
    "Short.transexponential": "Short.TransexponentialTheorem",
    "Short.Full.transexponential": "Short.Full.TransexponentialTheorem",
    "Short.kneser_graph": "Short.Kneser.GraphTheorem",
    "Short.kneser_classical": "Short.Kneser.ClassicalTheorem",
    "Short.tail_oMinimal": "Short.TailTheorem",
    "Short.kneser_region": "Short.Kneser.RegionTheorem",
    "Short.kneser_oMinimal": "Short.KneserTheorem",
}
TARGETS = [*PAIRS,
    "Short.Kneser.has_coordinate",
    "Short.Kneser.T_eq_expω",
    "Short.Kneser.holomorphic_map",
    "Short.Kneser.Seam.K_bound",
    "Short.Kneser.Seam.mass_re",
    "Short.Kneser.Seam.rate_lt_one",
    "Short.Kneser.Seam.extOp_cont",
    "Short.Kneser.Seam.act_contracts",
    "Short.Kneser.Seam.exists_density",
    "Short.Kneser.Seam.exists_extension",
    "Short.Kneser.Seam.transform_end",
    "Short.Kneser.Seam.upper_diverges",
    "Short.Kneser.region_of_divergence",
    "Short.exists_analytic_abel",
    "Short.tetration_growth",
    "Short.Kneser.exists_unique_upperPoint",
    "Short.Kneser.initialData_of_initialRegion",
    "Short.Kneser.initialData_iff_spec",
    "Short.regular_zeros",
    "Short.separated_rank",
    "Short.Descent.orbit_stabilizes",
    "Short.oMinimal_of_regularZeros",
    "Short.definable_analytic_transexponential",
    "Short.Kneser.expω_oMinimal",
    "Short.Full.expω_oMinimal",
    "Short.Kneser.IsCoordinate.unique",
    "Short.Kneser.IsUnivalentAbel.oMinimal",
    "Short.Kneser.IsUnivalentAbel.tetration_analytic",
    "Short.Kneser.IsUnivalentAbel.tetration_deriv_pos",
    "Short.Kneser.IsUnivalentAbel.definable_tetration",
    "Short.definable_restriction",
    "Short.definable_exp",
]
CMD = {
    "leanchecker": ["--from-export"],
    "lean4lean": ["--import"],
    "nanoda_bin": [],
    "con-ron": ["--verified", "--jobs=2"],
    "leanchecker-paranoid": ["--from-export"],
}

def digest(p):
    h = hashlib.sha256()
    with p.open("rb") as f:
        while block := f.read(1024 * 1024):
            h.update(block)
    return h.hexdigest()

def write_json(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

def run(argv, **kw):
    t = time.monotonic()
    print("Running", argv[0], flush=True)
    subprocess.run(argv, check=True, **kw)
    print(f"{argv[0]} succeeded in {time.monotonic() - t:.1f}s", flush=True)

def statement_path(out):
    dest = out / "isolated"
    (dest / "Short").mkdir(parents=True, exist_ok=True)
    paths = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    paths = [p for p in paths if not any((p / n).exists() for n in
             ("Short", "AbelFormalization", "DulacOmin", "DraftSeed"))]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [dest, *paths])))
    for m in ("LanguageStatement", "GraphStatement", "FullStatement", "KneserSpec", "KneserClassical",
              "TailStatement", "RegionStatement", "UnconditionalStatement"):
        src = Path("Short") / (m + ".lean")
        run(["lean", "-o", str(dest / src.with_suffix(".olean")), str(src)], env=env)
    return env

def export(module, names, p, env):
    print("Exporting", module, flush=True)
    with p.open("wb") as f:
        run(["leanexport", module, "--", *names], env=env, stdout=f)
    print(p.stat().st_size, "bytes", digest(p), flush=True)

def check_prefix(big, small):
    if small.stat().st_size < 1024:
        raise ValueError("The statement export is too short")
    with big.open("rb") as a, small.open("rb") as b:
        while block := b.read(1024 * 1024):
            if a.read(len(block)) != block:
                raise ValueError(f"The statement prefix differs at or before byte {a.tell()}")
    print("Byte-identical statement prefix, including dependencies and primitives", flush=True)

def main():
    os.chdir(ROOT)
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--workspace", action="store_true")
    ap.add_argument("--reuse-export", action="store_true", help="recheck saved proof bytes")
    ap.add_argument("-j", "--jobs", type=int, choices=range(1, 7), default=1,
                    help="maximum number of concurrent comparison and replay processes")
    ap.add_argument("--checkers", choices=list(CMD), nargs="+",
                    default=["leanchecker", "lean4lean", "nanoda_bin"])
    ns = ap.parse_args()
    if ns.workspace:
        import build
        build.setup()
        os.environ["PATH"] = str(build.lean.parent) + os.pathsep + os.environ["PATH"]
    if not os.getenv("LEAN_PATH"):
        raise RuntimeError("Run in lake env, or pass --workspace.")
    bin_dir = Path(subprocess.check_output(["lean","--print-prefix"],text=True).strip()) / "bin"
    os.environ["PATH"] = str(bin_dir) + os.pathsep + os.environ["PATH"]
    os.environ["LEAN_ABORT_ON_PANIC"] = "1"
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if PIN not in version:
        raise RuntimeError("Incorrect Lean version: " + version)
    print(version, flush=True)
    out = Path(".lake/replay")
    out.mkdir(exist_ok=True, parents=True)
    statements = out/"statements.ndjson"
    proof = out/"proof.ndjson"
    pairs = out/"pairs.json"
    names = out/"theorems.txt"
    write_json(pairs, PAIRS)
    names.write_text("\n".join(TARGETS)+"\n",encoding="utf-8")
    roots = [*PAIRS.values(), *PRIMITIVES]
    export("Short.UnconditionalStatement", roots, statements, statement_path(out))
    if ns.workspace:
        build.read("Short")
        invalid = [m for m in build.deps if not build.valid(m)]
        if invalid:
            raise RuntimeError("Rebuild before exporting: " + ", ".join(invalid))
        print(f"{len(build.deps)} module hashes match the workspace sources.", flush=True)
    if not ns.reuse_export:
        export("Short", [*roots, *TARGETS], proof, os.environ.copy())
    else:
        print("Reusing proof export", proof.stat().st_size, "bytes", digest(proof), flush=True)
    hashes = {p: digest(p) for p in (proof, statements, pairs, names)}
    check_prefix(proof, statements)
    os.environ.pop("LEAN_PATH",None)
    commands = [["lean","--run","CheckExport.lean",str(statements),str(proof),str(pairs),str(names)]]
    for name in ns.checkers:
        if not shutil.which(name):
            raise RuntimeError("Missing " + name)
        arg = proof
        if name == "nanoda_bin":
            arg = out/"nanoda.json"
            write_json(arg, {
                "use_stdin": False, "export_file_path": str(proof),
                "permitted_axioms": ALLOWED, "unpermitted_axiom_hard_error": True,
                "num_threads": 2, "nat_extension": True, "string_extension": True,
            })
        commands.append([name, *CMD[name], str(arg)])
    with ThreadPoolExecutor(max_workers=ns.jobs) as pool:
        list(pool.map(run, commands))
    if any(digest(p) != h for p, h in hashes.items()):
        raise RuntimeError("A verification input changed during the checks.")
    print("Passed all checks.", flush=True)
    write_json(out/"verified.json", {
        "lean": version, "checkers": ns.checkers, "theorems": TARGETS,
        "literal_proposition_types": PAIRS, "permitted_axioms": ALLOWED,
        "independent_statement_sha256": digest(statements),
        "proof_sha256": digest(proof), "proof_bytes": proof.stat().st_size,
    })

if __name__ == "__main__":
    main()

