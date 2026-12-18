"""Rational checks for Section 4. Run with Python 3, without -O.

On C = {y=z}, take a1=a^2, a2=a, lambda=2 and G=a/z. Its Euler
derivatives are 0 and -G, and |G|<2. Every coordinate slice has q=1.
F2=1-2G has a simple zero at y=2a. The example tests the need for
the reciprocal metric, independently of how the proof selects groups.
"""

from fractions import Fraction as Q


def test_charts():
    # Universal for 0<b<=B. After clearing denominators and cancelling b,
    # each upper bound increases with b. L bounds Lambda and h bounds beta.
    B = Q(1, 100)
    L, h = 1 + B / 8, B / 10
    # Bound the tail of exp(1) starting at 1/3! by a geometric series.
    assert Q(5, 2) + Q(1, 6) / (1 - Q(1, 4)) < Q(11, 4)
    assert Q(4, 11) - L * h > Q(1, 3)
    assert (1 + 2*B) * L / 10 < 1          # rho*|u| < 1+3b
    assert 3*L*h < 1 and 3*(1 + 3*B)*L / 10 < 1  # a1/(rho*|u|)
    assert (1 + B) / 8 < 2                 # (1+b)*Lambda < 1+3b
    # exp(x)<=1/(1-x) for 0<=x<1, by comparison of power series.
    assert (1 + 3*B)/8 + (1 + 4*B)*L/10 < 1  # polar bound < 1+4b
    assert 2*L/10 < 1                        # Cartesian bound < 1+4b
    # Packing beta-separated centers in a disc or an interval, using pi<4.
    assert h + 2*(1 + 3*B) < 20 and h + 8 < 100
    # For q>=1, sqrt(q)<=q and 2<=2q. Thus 4q(delta+length)/b
    # is at most (1/4)*q^2/(1+q)^2.
    assert 4*2*4 < 6**2 and Q(4*(2+6), 128) == Q(1, 4)


def test_inner_wall():
    b, q = Q(1, 500), 1
    R = 1 + 6*b
    epsilon = b**2 / (2**14 * (1+q)**4)
    t_max = Q(1, 10**9)
    # Universal for 0<t=sqrt(a)<=t_max and any wall |w2|=S, 1<=S<R.
    # H has radii t^3,t. In H, |y|, |z|, |w1|<t, each with valency 1.
    # On C the wall truncates H to a/S <= |y| <= t, since t*S<1.
    assert R*t_max < 1 and 2*t_max < 1
    assert 3*4*t_max**2 < epsilon            # flat area including w1
    assert 1 - t_max**2 >= Q(3, 4)           # w2 area/pi = S^2 - t^2
    # F2 maps a circle of radius r to a circle centered at 1 of radius
    # 2a/r, reversing orientation. The outer radius 2t is <1, the wall
    # radius 2S is >1. The clockwise wall therefore contributes +1.

    # Finite checks of the exact areas divided by pi and oriented windings.
    for m in (9, 18, 90):
        t = Q(1, 10**m)
        a = t**2
        for S in (1 + 5*b/2, 1 + 11*b/4):
            assert 1 + 2*b < S < 1 + 3*b < R
            inner = a / S
            assert t**3 < inner < 2*a < t
            flat = 2*(t**2 - inner**2)
            w1 = (a**2/inner)**2 - (a**2/t)**2
            w2 = (a/inner)**2 - (a/t)**2
            assert 0 < 4*flat < 4*(flat + w1) < epsilon
            assert w2 == S**2 - a >= Q(3, 4)
            cut_winding = -int(2*a/t > 1)    # lower cut misses C
            wall_winding = int(2*a/inner > 1)
            assert cut_winding == 0 and cut_winding + wall_winding == 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    test_charts()
    test_inner_wall()
    print("Universal bounds passed for 0<b<=1/100 and the inner-wall family.")
    print("Six finite checks passed. Cut winding 0, inner wall +1, one zero.")
