"""Sign slices of the polynomial-wall cells at the end of Section 11.3."""

from fractions import Fraction
from math import prod


def test_constant_chain():
    visits = 0
    for m in range(1, 33):
        nodes = [Fraction(j, 2 * m + 1) for j in range(2 * m + 2)]
        roots = nodes[1:-1]
        positive = 0
        for k, (left, right) in enumerate(zip(nodes, nodes[1:])):
            t = (left + right) / 2
            value = prod(t - a for a in roots)
            assert -1 < value < 1
            assert (value > 0) == (k % 2 == 0)
            positive += value > 0
            visits += 1
        assert positive == m + 1
    print(f"Constant chain on 32 cells: {visits} interval signs checked.")


if __name__ == "__main__":
    test_constant_chain()
