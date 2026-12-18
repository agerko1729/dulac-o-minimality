"""Check the Chebyshev chain example with exact integer arithmetic."""

from functools import reduce
from math import gcd


def add(a, b, c=1):
    z = a[:] + [0] * max(0, len(b) - len(a))
    for i, v in enumerate(b):
        z[i] += c * v
    while z and z[-1] == 0:
        z.pop()
    return z


def prod(a, b):
    z = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            z[i + j] += x * y
    return z


def cheb(n, poly):
    if not n:
        return [1]
    prev, cur = [1], poly
    for _ in range(1, n):
        prev, cur = cur, add([2*x for x in prod(poly, cur)], prev, -1)
    return cur


def derivative(a):
    return [k * a[k] for k in range(1, len(a))]


def primitive(a):
    d = reduce(gcd, a, 0)
    return [x // d for x in a] if d else []


def rem(a, b):
    """A positive multiple of the Euclidean remainder over the rationals."""
    while len(a) >= len(b):
        c = abs(b[-1])
        m = a[-1] if b[-1] > 0 else -a[-1]
        shifted = [0] * (len(a) - len(b)) + b
        a = primitive(add([c * v for v in a], shifted, -m))
    return a


def eval_at(a, x):
    v = 0
    for c in reversed(a):
        v = v * x + c
    return v


def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(x != y for x, y in zip(signs, signs[1:]))


def sturm(a):
    """Check squarefreeness and count roots in (-1, 1)."""
    seq = [primitive(a), primitive(derivative(a))]
    while seq[-1]:
        seq.append([-v for v in rem(*seq[-2:])])
    seq.pop()
    assert len(seq[-1]) == 1
    assert eval_at(a, -1) and eval_at(a, 1)
    return (variations(eval_at(p, -1) for p in seq)
            - variations(eval_at(p, 1) for p in seq))


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    cases = 0
    x = [0, 1]
    for alpha in range(2, 11):
        inner = cheb(alpha, x)
        # The last rule multiplies T'_alpha by one extra variable.
        assert len(derivative(inner)) == alpha
        for d in range(1, 11):
            test = cheb(d, inner)
            assert test == cheb(d * alpha, x)
            assert sturm(test) == d * alpha
            cases += 1
    print(f"{cases} exact compositions and simple-root counts passed.")


if __name__ == "__main__":
    main()
