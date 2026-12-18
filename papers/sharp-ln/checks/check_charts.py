"""Finite rational tests for logarithmic annulus charts. Python 3, stdlib.

x_i = -log|u_i| ranges from zero to T_i (None means infinity).
y = log|z| lies between affine walls L and U. No exponentials are
evaluated. These examples do not certify the general theorem.
"""

from fractions import Fraction as Q
from itertools import product


def check(T, upper, lower):
    n = len(T)
    slopes = [p - q for p, q in zip(upper, lower)]
    c, tau = Q(1, 7), Q(1, 512)
    old_margin = Q(1, 32)
    degree = max([1] + list(map(abs, upper + lower)))
    A = 10 * (n + 1) * (degree + 1)
    S = (n + 1) * A
    # Log enlargement (5.5) in the proof.
    rho = min(old_margin / (2*(1+S)), tau / (2*(1+n*degree)*(1+S)))
    U0 = -sum(p * r for p, r in zip(upper, T) if p > 0)
    L0 = U0 - c + sum(s * r for s, r in zip(slopes, T) if s < 0)

    def U(x):
        return U0 + sum(p * b for p, b in zip(upper, x))

    def L(x):
        return L0 + sum(q * b for q, b in zip(lower, x))

    def reflect(i, b):
        return T[i] - b if slopes[i] < 0 else b

    # Chart keys are (pivot, vertex). Pivot -1 uses the constant width c.
    vertices = ((0, 0), (1, 0), (1, 1))
    charts = {(-1, None): T + (c,)}
    for i, (r, s) in enumerate(zip(T, slopes)):
        if not s:
            continue
        if r is None:
            charts[i, None] = T + (None,)
        else:
            for j in range(3):
                charts[i, j] = T[:i] + (r / 2,) + T[i+1:] + (r / 2,)

    def image(key, w):
        i, j = key
        x, t = list(w[:-1]), w[-1]
        if i >= 0:
            h, k = w[i], w[-1]
            if j is None:
                d, v = h + k, k
            else:
                a, b, e = (vertices[(j + m) % 3] for m in range(3))
                d, v = (T[i]*f + h*(g-f) + k*(l-f) for f, g, l in zip(a, b, e))
            x[i] = reflect(i, d)
            t = c + sum(abs(slopes[m])*reflect(m, x[m]) for m in range(i))
            t += abs(slopes[i])*v
        return tuple(x) + (U(x) - t,)

    def recover(x, t):
        if t <= c:
            return (-1, None), x + (t,)
        t -= c
        for i, s in enumerate(slopes):
            d = reflect(i, x[i])
            if t > abs(s)*d:
                t -= abs(s)*d
                continue
            v = t / abs(s)
            if T[i] is None:
                j, h, k = None, d-v, v
            else:
                lengths = (T[i]-d, d-v, v)
                j = lengths.index(max(lengths))
                h, k = lengths[(j+1) % 3], lengths[(j+2) % 3]
            return (i, j), x[:i] + (h,) + x[i+1:] + (k,)
        raise AssertionError("Pivot missing")

    def slacks(xy):
        x, y = xy[:-1], xy[-1]
        return (U(x)-y, y-L(x)) + x + tuple(
            r-b for r, b in zip(T, x) if r is not None)

    # Extract the affine coefficients exactly. Minimize each slack over
    # the entire enlarged box, including its unbounded directions.
    origin = (Q(0),) * (n+1)
    axes = [tuple(Q(i == j) for j in range(n+1)) for i in range(n+1)]
    for key, widths in charts.items():
        i = key[0]
        start = image(key, origin)
        cols = [image(key, e) for e in axes]
        M = [[z-b for z in row] for b, row in zip(start, zip(*cols))]
        assert all(z.denominator == 1 and abs(z) <= A for row in M for z in row)
        # All base rows except the pivot are identity rows.
        assert all(tuple(M[j]) == axes[j] for j in range(n) if j != i)
        if i == -1:
            assert M[n][n] == -1
        else:
            assert abs(M[i][i]*M[n][n] - M[i][n]*M[n][i]) == abs(slopes[i])
        rows = [(b, [z-b for z in row]) for b, row in
                zip(slacks(start), zip(*(slacks(v) for v in cols)))]
        for j, (b, row) in enumerate(rows):
            assert all(a >= 0 or r is not None for a, r in zip(row, widths))
            assert b + sum(a*r for a, r in zip(row, widths) if a < 0) >= 0
            minimum = b + sum(a*(r+rho) if a < 0 else -a*rho
                              for a, r in zip(row, widths))
            assert minimum > (-tau if j < 2 else -old_margin)

    seen, count = set(), 0
    grid = (Q(0), Q(1, 4), Q(3, 4), Q(1))
    samples = [(Q(0), Q(1, 10**80), Q(1), Q(10**80)) if r is None
               else tuple(r*f for f in grid) for r in T]
    for x in product(*samples):
        total, depths = Q(0), {Q(0)}
        for w in [c] + [abs(s)*reflect(i, x[i]) for i, s in enumerate(slopes)]:
            depths.update(total + f*w for f in grid)
            total += w
        assert total == U(x) - L(x)
        for t in depths:
            key, w = recover(x, t)
            assert all(b >= 0 and (r is None or b <= r) for b, r in zip(w, charts[key]))
            assert image(key, w) == x + (U(x)-t,)
            seen.add(key)
            count += 1
    assert seen == set(charts)
    return count, len(charts)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    big = Q(10**80)
    runs = [check((a, b, Q(5), None), (2, -4, 1, -2), (-1, 3, 1, -7))
            for a, b in ((big, 1/big), (1/big, big))]
    runs.append(check((), (), ()))
    points, charts = map(sum, zip(*runs))
    print(f"Finite tests passed for {points} exact point recoveries in {len(runs)} examples.")
    print(f"Integral slopes, determinants and enlarged wall slack passed for {charts} charts.")
