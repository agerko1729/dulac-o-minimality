"""Theorem 5.1. Rational inequalities and finite examples, Python 3.8+."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path


def inequalities():
    # Cauchy estimate for g' at radius r/16 using its bound on radius r/2.
    assert 2 * Q(1, 8) / (1 - Q(1, 8)) < Q(1, 2)
    assert 8 * 64 * 4 < 4096                          # pi < 4
    # kappa=tau/(1000(l+1)(M+1)), 0<tau<1, 0<h<=1/4.
    # Termwise bounds on core and ordinary changes divided by tau/(l+1).
    kappa_max = Q(1, 1000)
    h_max = Q(1, 4)
    core = 8 * kappa_max / (1 - 2 * kappa_max)
    ordinary = 8 * kappa_max * h_max / 100
    assert core + ordinary < 1
    assert 4 * kappa_max / 100 < Q(1, 2)             # 4 gamma < h/2
    assert 1 / (1 - h_max) < 2                       # exp(h) < 2
    # In (5.5), Sh''/h' and (1+rM)Sh''/tau are at most
    # S/(2(1+S))<1/2. Add 2 tau relaxation and tau approximation.
    assert 2 + 1 + Q(1, 2) < 4
    assert Q(4, 32) < 1                              # 4 tau < 1/f
    # At z=+a,-a the two radius values have ratio 5/3.
    # log(5/3)>2/5 follows from integral_1^(5/3) 1/x dx.
    ratio = (1 + Q(1, 4)) / (1 - Q(1, 4))
    assert ratio == Q(5, 3) and (ratio - 1) / ratio == Q(2, 5)


def mixed_boxes():
    base = Path(__file__).resolve().parent
    path = base / 'check_charts.py'
    check = run_path(str(path))['check']
    big, points, charts = Q(10**180), 0, 0
    for k in range(1, 13):
        for a, b in ((big, 1/big), (1/big, big)):
            w, v = (k-5, 4-k, -k), (-7, 3*k, -2*k)
            p, q = check((a, b, None), w, v)
            points += p
            charts += q
    print(f"24 finite examples passed for {points} point recoveries "
          f"and {charts} enlarged chart domains.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    inequalities()
    print("Universal numerical inequalities for the core and the ends passed.")
    mixed_boxes()
