"""Build and audit the additional Lean results. Run with Python 3.11 or later."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import zipfile

ROOT = Path(__file__).resolve().parents[1]
CACHE = Path(".lake")
SHARP_REV = "fda4407556d02f19a08ecd7e69783d25ca8f55a1"
SPEISSEGGER_SHA = "25651a1e1de1d5f90e4c414c114883da68eda1642846e8b1b6352adf052b6971"
ENTRIES = {
    "speissegger": "Extensions",
    "kneser": "KneserComparison",
    "periods": "SharpPeriods",
    "sharp-periods": "PeriodFiltration",
    "sharp-ln": "PfaffianCharge",
}


def check_sources(directory, files):
    """Never silently reuse an edited archive extraction."""
    for name, content in files.items():
        path = directory / name
        if not path.is_file() or path.read_bytes() != content:
            raise SystemExit(f"Source mismatch at {path}. Restore the pinned sources.")


def speissegger(anc):
    raw = (anc / "lean-sources.json").read_bytes()
    if hashlib.sha256(raw).hexdigest() != SPEISSEGGER_SHA:
        raise SystemExit("Unexpected Speissegger archive")
    dest = CACHE / f"speissegger-{SPEISSEGGER_SHA[:12]}"
    if not dest.exists():
        subprocess.run([sys.executable, (anc / "extract.py").resolve(), dest.name],
                       cwd=CACHE, check=True)
    check_sources(dest, {n: s.encode() for n, s in json.loads(raw).items() if n.endswith(".lean")})
    return dest / "lean"


def sharp_ln():
    # Read the exact proof revision without switching branches or updating the manifest.
    cmd = ["git", "archive", "--format=zip", SHARP_REV, "SharpLN.lean", "SharpLN"]
    try:
        raw = subprocess.check_output(cmd)
    except subprocess.CalledProcessError:
        raise SystemExit(f"Missing SharpLN revision. Run git fetch origin {SHARP_REV}.")
    dest = CACHE / "sharp"
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        files = {n: archive.read(n) for n in archive.namelist() if n.endswith(".lean")}
        if not files or not all(re.fullmatch(r"SharpLN(?:/[\w]+)*\.lean", n) for n in files):
            raise SystemExit("Unexpected SharpLN archive layout")
        if not dest.exists():
            archive.extractall(dest, files)
    check_sources(dest, files)
    return dest


def library(name, src, roots, strict=True):
    # Ancillary files have flat module names. Give Lake their exact roots.
    flags = "leanOptions = { autoImplicit = false, warningAsError = true }\n" if strict else ""
    return (f'\n[[lean_lib]]\nname = "{name}"\nsrcDir = "{src.as_posix()}"\n'
            f"roots = {json.dumps(roots)}\n{flags}")


def flat(name, src):
    return library(name, src, sorted(p.stem for p in src.glob("*.lean")))


def setup(group):
    if group == "periods":
        return ["lake"], Path("SharpPeriods"), Path("docs/period-targets.txt")
    paper = Path("papers") / group
    src = paper / "formal"
    config = Path("lakefile.toml").read_text(encoding="utf-8")
    if group == "speissegger":
        anc = paper / "anc"
        config += library("Speissegger", speissegger(anc), ["Speissegger"])
        config += flat("Ancillary", anc)
    elif group == "kneser":
        for name in ("Short", "AbelFormalization"):
            config += library(name, paper / "lean", [name], strict=False)
    elif group in ("sharp-ln", "sharp-periods"):
        config += library("SharpLN", sharp_ln(), ["SharpLN"], strict=False)
    config += flat("Supplement", src)
    cfg = CACHE / f"{group}.toml"
    cfg.write_text(config, encoding="utf-8")
    return ["lake", "-f", str(cfg)], src, src / "targets.txt"


def check_export(path, targets):
    """Check target coverage and axioms in the actual leanexport stream."""
    pending = {tuple(n.split(".")) for n in targets}
    allowed = {("propext",), ("Classical", "choice"), ("Quot", "sound")}
    names = {0: ()}
    with path.open("rb") as stream:
        for line in stream:
            if line.startswith(b'{"in":'):
                obj = json.loads(line)
                field = obj["str"] if "str" in obj else obj["num"]
                part = field["str"] if "str" in field else field["i"]
                names[obj["in"]] = (*names[field["pre"]], part)
            elif line.startswith(b'{"thm":'):
                thm = json.loads(line)["thm"]
                if "value" in thm:
                    pending.discard(names[thm["name"]])
            elif line.startswith(b'{"axiom":'):
                ax = names[json.loads(line)["axiom"]["name"]]
                if ax not in allowed:
                    raise SystemExit(f"Unexpected exported axiom {ax}")
    if pending:
        missing = sorted(".".join(n) for n in pending)
        raise SystemExit(f"Missing exported theorem bodies: {missing}")


def audit(group, lake, src, targets, replay):
    entry = ENTRIES[group]
    subprocess.run([*lake, "env", "lean", "--run", "scripts/AuditAdditions.lean",
                    entry, src, targets], check=True)
    if replay:
        names = [line.split()[0] for line in targets.read_text(encoding="utf-8").splitlines()]
        export = CACHE / f"{group}.ndjson"
        with export.open("wb") as stream:
            subprocess.run([*lake, "env", "leanexport", entry, "--", *names],
                           stdout=stream, check=True)
        check_export(export, names)
        subprocess.run([*lake, "env", "leanchecker", "--from-export", export], check=True)


def check(group, replay):
    lake, src, targets = setup(group)
    subprocess.run([*lake, "build", "+" + ENTRIES[group]], check=True)
    audit(group, lake, src, targets, replay)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", choices=ENTRIES)
    parser.add_argument("--replay", action="store_true", help="Export targets and run leanchecker")
    args = parser.parse_args()
    os.chdir(ROOT)
    CACHE.mkdir(exist_ok=True)
    check(args.group, args.replay)
