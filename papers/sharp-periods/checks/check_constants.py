"""Exact inequality checks for Theorem 7.1. Python 3.8+, standard library only.

No sampling. For b in (0, 1/10), substitute b=X/(10(1+X)) and
clear denominators. For q>=1, substitute sqrt(q)=1+X. Nonnegative
numerator coefficients certify signs with X>0 and X>=0 respectively.
The only transcendental inputs are pi<4 and exp(u)<=1/(1-u) on
[0,1), by comparison of the Taylor series. We bound e separately.
This program does not verify the geometric or analytic assertions.
"""
from fractions import Fraction as F
from math import factorial


def check(ok, text):
    if not ok:
        raise ArithmeticError(text)


def add(a, b):
    c = [F(0)] * max(len(a), len(b))
    for p in (a, b):
        for i, x in enumerate(p):
            c[i] += x
    return c


def scale(a, r):
    return [x*r for x in a]


def minus(a, b):
    return add(a, scale(b, -1))


def mul(a, b):
    c = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def power(a, n):
    r = [F(1)]
    for _ in range(n):
        r = mul(r, a)
    return r


def transform(p, num, den):
    """Compute den^d * p(num/den), d=len(p)-1, lowest powers first."""
    r = [F(0)]
    for i, x in enumerate(p):
        r = add(r, scale(mul(power(num, i), power(den, len(p)-1-i)), x))
    return r


def certify(label, p, *, closed=False):
    if closed:  # p is a polynomial in sqrt(q)
        num, den = [1, 1], [1]
    else:       # p is a polynomial in b
        num, den = [0, 1], [10, 10]
    c = transform(p, num, den)
    check(all(x >= 0 for x in c) and any(c), label)
    if closed:
        check(c[0] > 0, label + " at q=1")
    print(f"{label}    " + ", ".join(str(x) for x in c))


def main():
    # Terms from 1/5! on have successive ratios at most 1/6.
    e_upper = sum(F(1, factorial(i)) for i in range(5)) + F(1, 120)*F(6, 5)
    check(e_upper < F(11, 4), "bound on e")
    # pi < 4 implies 2 sqrt(2 pi) < 6.
    check(4 * 2 * 4 < 6**2, "length prefactor")

    lam = [1, F(1, 8)]
    v = mul(lam, [0, F(1, 10)])
    print("Numerator coefficients in ascending powers of X")
    certify("1 - Lambda*beta", minus([1], v))
    certify("4/11 - Lambda*beta - 1/3", minus([F(4, 11)-F(1, 3)], v))
    certify("1+3b - (1+2b)(1+Lambda*beta)",
            minus([1, 3], mul([1, 2], add([1], v))))
    certify("1+3b - (1+b)Lambda", minus([1, 3], mul([1, 1], lam)))
    phase = minus(mul([1, 4], minus([1], v)), mul([1, 3], lam))
    check(phase == [0, F(62, 80), -F(63, 80), -F(4, 80)], "phase identity")
    certify("(1+4b)(1-Lambda*beta) - (1+3b)Lambda", phase)
    certify("b - 2 Lambda*beta", minus([0, 1], scale(v, 2)))

    # delta+L < b(2+6 sqrt(q))/(128(1+q)^2). At most 2q loops
    # exclude a total length at most 4q(delta+L) in the b-wide interval.
    s = [0, 1]
    q = power(s, 2)
    reserved = minus(scale(power(add([1], q), 2), 8),
                     mul(q, add([2], scale(s, 6))))
    certify("8(1+q)^2 - q(2+6 sqrt(q))", reserved, closed=True)

    # Divide each height drop by 2^(s-1), s>=1. Treat n as indeterminate.
    n = [0, 1]
    h = scale(n, 2)
    check(minus(h, scale(minus(n, [1]), 2)) == [2, 0], "slice drop")
    check(minus(h, n) == n, "strip drop")
    check(minus(h, minus(h, [1])) == [1, 0], "phase drop")
    # Check the multipliers of W and V in the count, with M indeterminate.
    M = [0, 1]
    cuts = scale(add(scale(M, 2), [1]), 2)
    check(cuts == [2, 4] and add(M, cuts) == [2, 5], "total count")
    print("All seven inequalities, the height drops and the total count passed.")


if __name__ == "__main__":
    main()

