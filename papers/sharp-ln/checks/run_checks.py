"""Run the manuscript's eight example checks using only the standard library."""

from pathlib import Path
from runpy import run_path


CHECKS = (
    "check_boundaries.py",
    "test_metric.py",
    "check_charts.py",
    "test_radii.py",
    "test_transfer.py",
    "test_branch.py",
    "test_domain.py",
    "test_chain.py",
)


def main():
    if not __debug__:
        raise SystemExit("Enable assertions by running Python without -O.")
    here = Path(__file__).resolve().parent
    for name in CHECKS:
        print(f"\n{name}", flush=True)
        run_path(str(here / name), run_name="__main__")
    print(f"\nCompleted {len(CHECKS)} checks. These examples do not certify the proof.")


if __name__ == "__main__":
    main()
