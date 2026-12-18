"""Finite exact checks for the review of Proposition 11.1.

Run with Python 3, without -O. No third-party modules are needed.
These checks test examples and numerical inequalities, not the theorem.
"""
from fractions import Fraction as Q
from itertools import product
from math import inf

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def zprod(z, w):
    a, b = z
    c, d = w
    return a*c - b*d, a*d + b*c


def test_continuation():
    # Generate rational complex roots near the moving center, square them
    # and check the two derivative rows by implicit differentiation.
    seen = {}
    n = 0
    for j in range(-63, 64):
        s = Q(j, 32)
        center = (1-s*s)/(1+s*s), 2*s/(1+s*s)
        a0, b0 = zprod(center, center)
        for du, dv in product((Q(-1,100), Q(0), Q(1,100)), repeat=2):
            u, v = center[0]+du, center[1]+dv
            a, b = zprod((u,v), (u,v))
            assert max(abs(a-a0), abs(b-b0)) < Q(1,10)
            assert du*du + dv*dv < Q(1,4)
            assert (u+center[0])**2 + (v+center[1])**2 > Q(1,4)
            den = 2*(u*u + v*v)
            da, db = (u/den,-v/den), (v/den,u/den)
            assert zprod((2*u,2*v),da) == (1,0)
            assert zprod((2*u,2*v),db) == (0,1)
            seen.setdefault((a,b,u),set()).add(db[0])
            n += 1
    assert seen[-1,0,0] == {Q(-1,2), Q(1,2)}
    print(f"Square-root selection and derivatives: {n} rational lifts.")


def intersects(i, j, close_i=False):
    # Cells are open intervals or points. Intersect i with closure(j).
    l, r = i
    a, b = j
    if l == r:
        return a <= l <= b
    if close_i:
        return a <= r and b >= l
    return a < r and b > l


def components(rects, close_both=False):
    def adjacent(c, d):
        return (all(intersects(i,j,close_both) for i,j in zip(c,d))
                or all(intersects(j,i,close_both) for i,j in zip(c,d)))
    todo = set(range(len(rects)))
    blocks = []
    while todo:
        root = todo.pop()
        indices, stack = {root}, [root]
        while stack:
            i = stack.pop()
            nb = {j for j in todo if adjacent(rects[i],rects[j])}
            indices |= nb
            stack.extend(nb)
            todo -= nb
        blocks.append(indices)
    return blocks


def test_open_fibers():
    # E_x = {w != 0 or xt > 1}. The passage escapes to infinity as x -> 0.
    splits = [Q(0)] + [Q(e)*Q(10)**p for p in range(-75,76)
                          for e in (-1,1)]
    for x in splits:
        cut = 1/x if x else Q(0)
        t = [(-inf,cut),(cut,cut),(cut,inf)]
        w = [(-inf,0),(0,0),(0,inf)]
        rects = []
        for i,j in product(range(3),repeat=2):
            if j != 1 or (x > 0 and i == 2) or (x < 0 and i == 0):
                rects.append((t[i],w[j]))
        comps = components(rects)
        assert len(comps) == (1 if x else 2)
        if not x:
            assert len(components(rects,close_both=True)) == 1
            assert all(len({rects[i][1] for i in c})==1 for c in comps)
    # Fiber closure of w=x/t, t>0, at x=0 has w=0.
    # Total closure contains (0,0,1), taking x=t -> 0.
    for j in range(1,76):
        t = Q(1,10**j)
        assert t/t == 1 and Q(0)/t == 0
    print(f"Open fibers and directed incidences: {len(splits)} base values.")


def test_growth():
    cases = 0
    for K,a,T in product(range(2,45), (1,2,9,53), (2,3,13,10**17)):
        b = 1000*(K+2)**4
        e = 10*(b+1)**2*(a+1)
        size = T**a
        candidates = [b*(size+b+2), b*(1+size)**2*size, size**2+size+1,
                      1+size+K*size, (size+1)**2]
        # If integer n has bit length <= e*floor(log_2(T)), then n<T**e.
        assert all(n.bit_length() <= e*(T.bit_length()-1) for n in candidates)
        assert 2*size+2 <= 4*size <= T**(a+2)
        cases += 1
    for L in list(range(2,151))+[10**10,10**30]:
        # Max at p=ell=L. One domain and graph per entry, input and output.
        assert 1+(2*L*L+2)*L <= 4*(L+1)**3
        assert 2*L+1 <= 4*L+2
    print(f"Budget updates: {cases} exponent tests and 151 single-index tests.")


def test_coverage():
    # Exact scalar diagonal intersections and omitted sine turning points,
    # measured in multiples of pi. The scalar h_n is strictly increasing.
    for n in range(1,121):
        roots = {Q(j,n) for j in range(-2*n,2*n+1) if abs(Q(j,n))<1}
        turns = [Q(2*j+1,2) for j in range(-2*n,2*n)
                 if abs(Q(2*j+1,2)) < n]
        assert len(roots) == 2*n-1 and len(turns) == 2*n
    print("Coverage and root counts: 120 frequencies.")


def test_fixed_restriction():
    # The phase is (1+y)/(a-y), and the jth diagonal root has phase j.
    visits = 0
    for n in list(range(2,121)) + [10**6,10**35]:
        a = 1 + Q(1,n)
        def root(j):
            return (a*j-1)/(j+1)
        assert root(0)==-1 and root(2*n)==1
        if n<=120:
            indices=range(1,2*n)
        else:
            indices=(1,n,2*n-1)
        for j in indices:
            y=root(j)
            assert -1<y<1 and root(j-1)<y<root(j+1)
            v=1/(a-y)
            assert (1+y)*v==j and v+(1+y)*v**2==(a+1)*v**2
            assert 0<v<n and 1+v**2*(-1)**j/(2*n*n)>Q(1,2)
            visits+=1
        # Uniform majorants on |y|<1/8 by the triangle inequality.
        r = Q(1,8)
        V = 1/(a-r)
        phase_error = (a+1)*r/(a*(a-r))
        assert V<=Q(8,7) and phase_error<=Q(2,7)
        # pi < 22/7, cosh(1) < 2 from the series. Hence |cos(pi*phase)|<2.
        assert phase_error*Q(22,7)<1
        perturb = V**2/(n*n)
        assert perturb <= Q(16,49) and 1/(1-perturb)<=Q(49,33)
    print(f"Fixed restriction: {visits} rational roots and 121 disc bounds.")


if __name__ == "__main__":
    test_continuation()
    test_open_fibers()
    test_growth()
    test_coverage()
    test_fixed_restriction()
