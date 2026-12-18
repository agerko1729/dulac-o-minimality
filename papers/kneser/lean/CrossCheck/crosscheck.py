"""Run after `lake build Short` with `lake env python CrossCheck/crosscheck.py`.

Requires Python 3.9+ and the project's pinned Lean toolchain. The replay
inputs, logs and verified.json go in .lake/crosscheck. In that directory
the commands in verified.json can run without any external LEAN_PATH.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OUT = ROOT / ".lake/crosscheck"
STATEMENT = "KneserChallenge.Statement"
THEOREM = "KneserChallenge.verified"
CHECKERS = ["leanchecker", "lean4lean", "nanoda_bin"]
BLOCK = 1024 * 1024
RELEASE_MANIFEST = "9054910b09346ace75345cb70318b78d27bef5fb50bd4d4120ec76d69a7d433c"


def path_env(*paths):
    return dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))


def lake_paths():
    """Keep only dependency libraries listed by Lake, in Lake's order."""
    manifest = json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))
    lib = Path(".lake/build/lib/lean")
    pkgdir = ROOT / manifest["packagesDir"]
    libs = {(pkgdir / pkg["name"] / lib).resolve() for pkg in manifest["packages"]}
    paths = [Path(p).resolve() for p in os.getenv("LEAN_PATH", "").split(os.pathsep) if p]
    deps = [p for p in paths if p in libs]
    project = lib.resolve()
    if (pkgdir / "mathlib" / lib).resolve() not in deps or project not in paths:
        raise RuntimeError("Run under lake env in the project directory.")
    if project in deps or not (project / "Short.olean").is_file():
        raise RuntimeError("Run lake build Short in a clean project first.")
    return project, deps


def extend_export(modules, roots, path, env, before):
    """Compare a fresh export with the saved prefix byte for byte, then append.

    This avoids storing two copies of the project proof. No output is
    certified until the exporter exits successfully and all checks finish.
    """
    print("Extending", path.name, "from", *modules, flush=True)
    args = ["leanexport", *modules, "--", *roots]
    digest = hashlib.sha256()
    with path.open("r+b") as f, subprocess.Popen(args, env=env, stdout=subprocess.PIPE) as p:
        try:
            while chunk := f.read(BLOCK):
                if p.stdout.read(len(chunk)) != chunk:
                    raise ValueError(f"{path.name} prefix mismatch by byte {f.tell()}")
                digest.update(chunk)
            if digest.hexdigest() != before:
                raise ValueError(f"{path.name} changed before extension")
            size = f.tell()
            while chunk := p.stdout.read(BLOCK):
                digest.update(chunk)
                f.write(chunk)
            if p.wait() != 0:
                raise subprocess.CalledProcessError(p.returncode, args)
            if f.tell() == size:
                raise ValueError(f"No new declarations in {path.name}")
        except BaseException:
            p.kill()
            raise
    print(path.name, "identical prefix of", size, "bytes,", path.stat().st_size,
          "bytes total,", digest.hexdigest(), flush=True)
    return digest.hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("-j", "--jobs", type=int, choices=range(1, 5), default=1,
                    help="maximum simultaneous Lake comparison and kernel replay processes")
    ap.add_argument("--expect-release", action="store_true",
                    help="require exact agreement with both release export hashes")
    ns = ap.parse_args()
    jobs = ns.jobs
    os.chdir(ROOT)
    OUT.mkdir(parents=True, exist_ok=True)
    receipt = OUT / "verified.json"
    receipt.unlink(missing_ok=True)
    original = json.loads(Path("verification.json").read_text(encoding="utf-8"))
    manifest = Path("source-sha256.txt").read_bytes()
    if not (hashlib.sha256(manifest).hexdigest() == original["source_manifest_sha256"]
            == RELEASE_MANIFEST):
        raise ValueError("Source checksum manifest differs from verification.json")
    expected = {name: h for h, name in
                (line.split(maxsplit=1) for line in manifest.decode("utf-8").splitlines())}
    def check_manifest():
        for name, sha in expected.items():
            if hashlib.sha256(Path(name).read_bytes()).hexdigest() != sha:
                raise ValueError("Changed project file " + name)
    check_manifest()
    print("Verified", len(expected), "original file hashes", flush=True)
    sys.path.insert(0, str(ROOT))
    sys.dont_write_bytecode = True
    import verify as v

    if (v.ROOT != ROOT or original["literal_proposition_types"] != v.PAIRS or
            original["theorems"] != v.TARGETS or original["checkers"] != CHECKERS or
            original["permitted_axioms"] != v.ALLOWED):
        raise ValueError("Verification settings differ from the release")
    inputs = [ROOT / n for n in ("verify.py", "CheckExport.lean", "verification.json",
                                  "source-sha256.txt", "lake-manifest.json")]
    inputs += [HERE / n for n in ("Challenge.lean", "ChallengeProof.lean", "crosscheck.py")]
    hashes = {p: v.digest(p) for p in inputs}

    project, deps = lake_paths()
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], encoding="utf-8").strip())
    os.environ["PATH"] = str(prefix / "bin") + os.pathsep + os.environ["PATH"]
    os.environ["LEAN_ABORT_ON_PANIC"] = "1"
    os.environ.pop("LEAN_SRC_PATH", None)
    version = subprocess.check_output(["lean", "--version"], encoding="utf-8").strip()
    if v.PIN not in version:
        raise RuntimeError("Wrong Lean version " + version)
    for name in ["leanexport", *CHECKERS]:
        if not shutil.which(name):
            raise RuntimeError("Missing " + name)
    print(version, flush=True)

    q, p = OUT / "statements.ndjson", OUT / "proof.ndjson"
    roots = [*v.PAIRS.values(), *v.PRIMITIVES]
    proof_roots = [*roots, *v.TARGETS]
    project_hashes, matches = {}, {}
    with TemporaryDirectory(dir=OUT) as tmp:
        work = Path(tmp)
        challenge, adapter = work / "statement", work / "proof"
        challenge.mkdir()
        adapter.mkdir()
        # Challenge cannot see even the project's statement modules. The
        # adapter can see the built project and this fresh Challenge only.
        os.environ["LEAN_PATH"] = os.pathsep.join(map(str, deps))
        v.run(["lean", "-o", str(challenge / "Challenge.olean"), "Challenge.lean"],
              cwd=HERE, env=path_env(*deps))
        isolated = v.statement_path(work)
        v.run(["lean", "-o", str(adapter / "ChallengeProof.olean"), "ChallengeProof.lean"],
              cwd=HERE, env=path_env(challenge, project, *deps))

        module = "Short.UnconditionalStatement"
        v.export(module, roots, q, isolated)
        v.export("Short", proof_roots, p, path_env(project, *deps))
        v.check_prefix(p, q)
        project_sizes = {"statement_bytes": q.stat().st_size, "proof_bytes": p.stat().st_size}
        for path, key in ((q, "independent_statement_sha256"), (p, "proof_sha256")):
            project_hashes[key] = v.digest(path)
            matches[key] = project_hashes[key] == original[key]
            print("Project", key, "matches verification.json =", matches[key],
                  "(release", original[key] + ")", flush=True)
        if not all(matches.values()):
            if ns.expect_release:
                raise RuntimeError("Strict comparison of release export hashes failed.")
            print("Release hashes differ. Continuing with all checks on the fresh exports.",
                  flush=True)

        isolated["LEAN_PATH"] = str(challenge) + os.pathsep + isolated["LEAN_PATH"]
        hashes[q] = extend_export([module, "Challenge"], [*roots, STATEMENT], q,
                                  isolated, project_hashes["independent_statement_sha256"])
        hashes[p] = extend_export(["ChallengeProof"], [*proof_roots, STATEMENT, THEOREM], p,
                                  path_env(adapter, challenge, project, *deps),
                                  project_hashes["proof_sha256"])

    # The statement and proof tails have different indices in NDJSON.
    # Compare their declarations (and all dependencies) via Lake.compareAt.
    pairs = {**v.PAIRS, THEOREM: STATEMENT}
    targets = [*v.TARGETS, THEOREM]
    v.write_json(OUT / "pairs.json", pairs)
    (OUT / "theorems.txt").write_text("\n".join(targets) + "\n", encoding="utf-8")
    v.write_json(OUT / "nanoda.json", {
        "use_stdin": False, "export_file_path": p.name, "permitted_axioms": v.ALLOWED,
        "unpermitted_axiom_hard_error": True, "num_threads": 2,
        "nat_extension": True, "string_extension": True,
    })
    shutil.copyfile(ROOT / "CheckExport.lean", OUT / "CheckExport.lean")
    hashes[OUT / "CheckExport.lean"] = expected["CheckExport.lean"]
    for name in ("pairs.json", "theorems.txt", "nanoda.json"):
        hashes[OUT / name] = v.digest(OUT / name)
    commands = [["lean", "--run", "CheckExport.lean", q.name, p.name, "pairs.json", "theorems.txt"]]
    commands += [[c, *v.CMD[c], "nanoda.json" if c == "nanoda_bin" else p.name] for c in CHECKERS]
    os.environ.pop("LEAN_PATH", None)

    def replay(cmd):
        log = OUT / (cmd[0] + ".log")
        with log.open("wb") as f:
            v.run(cmd, cwd=OUT, stdout=f, stderr=subprocess.STDOUT)
        print("Saved", log.name, flush=True)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(replay, commands))
    result = (OUT / "lean.log").read_text(encoding="utf-8")
    print(result, flush=True)
    sizes = re.search(r"Declarations in independent input (\d+), in proof (\d+)\.", result)
    if not sizes:
        raise RuntimeError("Lake comparison did not report declaration counts")
    for path, h in hashes.items():
        if v.digest(path) != h:
            raise RuntimeError(f"Input changed during verification: {path}")
    check_manifest()
    v.write_json(receipt, {
        "source_manifest_sha256": RELEASE_MANIFEST, "manifest_entries_checked": len(expected),
        "lean": version, "checkers": CHECKERS, "theorems": targets,
        "literal_proposition_types": pairs, "permitted_axioms": v.ALLOWED,
        "strict_export_comparison": ns.expect_release,
        "project_exports": {**project_sizes, **project_hashes, "matches_release": matches},
        "byte_prefixes_checked": [
            ["project statements", "project proof"], ["project statements", "combined statements"],
            ["project proof", "combined proof"]],
        "independent_statement_sha256": hashes[q], "proof_sha256": hashes[p],
        "statement_bytes": q.stat().st_size, "proof_bytes": p.stat().st_size,
        "declarations_statement": int(sizes[1]), "declarations_proof": int(sizes[2]),
        "replay_commands": commands,
        "input_sha256": {path.relative_to(ROOT).as_posix(): h for path, h in hashes.items()},
    })
    print("All comparisons and replays passed. Saved", receipt, flush=True)


if __name__ == "__main__":
    main()
