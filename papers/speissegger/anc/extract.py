"""Restore the Lean sources and verification records in a new directory."""
import hashlib
import json
from pathlib import Path
import re
import sys

SHA256 = "25651a1e1de1d5f90e4c414c114883da68eda1642846e8b1b6352adf052b6971"


def safe(part):
    return (re.fullmatch(r"[A-Za-z0-9_-]+(?:\.[A-Za-z0-9_-]+)*", part)
            and not re.fullmatch(r"CON|PRN|AUX|NUL|COM[0-9]|LPT[0-9]",
                                 part.split(".")[0].upper()))


def main():
    if len(sys.argv) != 2 or not safe(sys.argv[1]):
        sys.exit("Usage: python extract.py new-folder")
    raw = Path(__file__).with_name("lean-sources.json").read_bytes()
    if hashlib.sha256(raw).hexdigest() != SHA256:
        sys.exit("Checksum mismatch for lean-sources.json")
    files = json.loads(raw)
    for name in files:
        if not all(safe(p) for p in name.split("/")):
            sys.exit("Unsafe path in lean-sources.json")
    root = Path(sys.argv[1])
    try:
        root.mkdir(mode=0o700)
    except FileExistsError:
        sys.exit("The destination already exists. Choose a new folder name.")
    for name, source in files.items():
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as out:
            out.write(source.encode("utf-8"))
    print(f"Restored {len(files)} files in {root}.")


if __name__ == "__main__":
    main()
