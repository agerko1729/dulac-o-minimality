"""Check the source bytes cited in the paper. No Lean check runs here."""
from hashlib import sha256
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
root = HERE / "lean"
bundle_sha = "6f58e6171e3f1eda656acb7a15d61bee4bfd69286aa8f64348260cea2b26a11c"
manifest_sha = "9054910b09346ace75345cb70318b78d27bef5fb50bd4d4120ec76d69a7d433c"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def main():
    inputs = {}
    manifest = (root / "source-sha256.txt").read_bytes()
    require(sha256(manifest).hexdigest() == manifest_sha, "Manifest mismatch")
    for entry in manifest.decode().splitlines():
        expected, name = entry.split(maxsplit=1)
        raw = (root / name).read_bytes()
        require(sha256(raw).hexdigest() == expected, "Mismatch in " + name)
        inputs[name] = raw.decode("utf-8")
    require(len(inputs) == 718, "Incomplete manifest")
    for name in ("LICENSE", "UPSTREAM.md", "verification.json", "source-sha256.txt",
                 "CrossCheck/Challenge.lean", "CrossCheck/ChallengeProof.lean",
                 "CrossCheck/crosscheck.py", "CrossCheck/Control.lean",
                 "CrossCheck/controls.py", "CrossCheck/cache.py"):
        inputs[name] = (root / name).read_bytes().decode("utf-8")
    encoded = (json.dumps(inputs, ensure_ascii=False, sort_keys=True, indent=1) + "\n").encode()
    require(sha256(encoded).hexdigest() == bundle_sha, "Supplement mismatch")
    require(bundle_sha in (HERE / "paper.tex").read_text("utf-8"), "Source digest absent in paper")
    checked = json.loads((HERE / "checks/checked.json").read_bytes())
    for name, digest in checked["input_sha256"].items():
        if not name.startswith(".lake/"):
            require(sha256(inputs[name].encode()).hexdigest() == digest, "Mismatch in " + name)
    print("Matched 728 source and documentation files, including 715 Lean files.")
    print("This checks bytes only. See README.md for the proof checks.")


if __name__ == "__main__":
    main()
