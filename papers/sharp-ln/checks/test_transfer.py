"""Selected rational and integer checks for the graph extensions.

The tests are not a formalization of the proof.
"""
from fractions import Fraction as Q
from itertools import product


def test_costs():
    # For M >= 1, the scalar assignment is bounded by
    # 1+M+F(F+2)(M+2) <= [2+3 F(F+2)] M.
    # This coefficient comparison checks the remaining inequality for all F>=0.
    target = (64, 96, 48, 8)  # 8(F+2)^3, ascending powers
    needed = (2, 6, 3, 0)
    assert all(a >= b for a, b in zip(target, needed))
    checks = 0
    for F in range(2, 29):
        for p in range(1, F):
            for length in range(1, F - p + 1):
                # Include an arbitrary pre-existing base predicate of degree 0.
                for D in (1, 2, 17, 10**7):
                    K = F
                    M = D + (F + 2)**2
                    for i in range(1, length + 1):
                        # G, i-1 previous graphs, one input rule.
                        v = p + i + 1
                        rhs_d = (i + 1) * (M + 2)
                        rhs_k = K + v + 1
                        assert rhs_k <= K + 2*F + 3
                        assert 1 + M + p*rhs_d <= 8*(F + 2)**3 * M
                        K += 2*F + 3
                        M *= 8*(F + 2)**3
                        checks += 1
                    assert K + 2*F + 2 <= K + 2*F + 3
                    assert (length + 2)*(M + 2) <= 8*(F + 2)**3 * M
    print(f"Scalar substitution majorant and {checks} iterated updates passed.")


def test_reverse_iteration():
    # Sample U,V and initial exponent to detect reversal of the format indices.
    U = lambda F: 2*F + 1
    V = lambda F, b: (F + 1) * (1 + b)**2
    def reference(h, F):
        return 3*F if not h else V(F, reference(h-1, U(F)))
    for h, F in product(range(10), range(1, 21)):
        stack = [F]
        for _ in range(h):
            stack.append(U(stack[-1]))
        value = 3*stack.pop()
        while stack:
            value = V(stack.pop(), value)
        assert value == reference(h, F)
    L = 1
    for i in range(60):
        assert L == (3**(i+1) - 1)//2
        L = 1 + 3*L
    print("200 reverse stage iterations and 60 partition depths passed.")


def test_partial_rule():
    # Actual and unselected points at each singular join.
    t = Q(1, 2)
    def f(x):
        return 0 if x <= 0 else x*x if x <= t else x-Q(1, 4)
    def P(x, y):
        if not y:
            return 0
        if y == x*x:
            return 2*x
        return None if not x else 1
    def L(x, y):
        return x == 0 or y == 0 or y == x*x
    for j in range(-399, 400):
        x = Q(j, 400)
        assert P(x, f(x)) == (0 if x <= 0 else 2*x if x <= t else 1)
        assert L(x, f(x)) == (x <= t)
    for n in range(3, 260):
        d = Q(1, n)
        assert P(0, d) is None and L(0, d) and f(0) != d
        x = t + d
        assert L(x, x*x) and x*x - f(x) == d*d
        assert L(t, f(t)) and P(t, f(t)) == 1
    print("799 partial-rule points and 257 pairs of excluded points passed.")


def test_nontriangular_crossing():
    # The discrepancy h(t)=t^3-t shows why checking selected zeros is unsafe.
    slopes = [3*t*t-1 for t in (-1, 0, 1)]
    assert slopes == [2, -1, 2]
    # In a coupled sine rule with phase 2*pi*n*x, count all integer multiples
    # of pi in the open interval. No numerical evaluation of sine is used.
    for n in range(1, 151):
        roots = [Q(j, 2*n) for j in range(1, 2*n)]
        assert all(0 < x < 1 and (2*n*x).denominator == 1 for x in roots)
        assert len(set(roots)) == 2*n-1
    print("The omitted downward crossing and 150 bounded sine cases passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    test_costs()
    test_reverse_iteration()
    test_partial_rule()
    test_nontriangular_crossing()
