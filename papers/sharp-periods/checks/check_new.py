"""Selected exact tests for the new geometric construction, Python 3.8+.

Finite tests, not a proof checker. No nonstandard dependencies.
"""
from fractions import Fraction as F
from period_bounds import affine, example, formula, hierarchy_capped

def pol(a):
    t=list(map(F,a))
    while t and not t[-1]:t.pop()
    return t
def scale(a,n):
    return pol(x*n for x in a)
def add(a,b):
    t=[F(0)]*max(len(a),len(b))
    for i,x in enumerate(a): t[i]+=x
    for i,x in enumerate(b): t[i]+=x
    return pol(t)
def mul(a,b):
    t=[F(0)]*(len(a)+len(b))
    for i,x in enumerate(a):
        for j,y in enumerate(b): t[i+j]+=x*y
    return pol(t)
def der(a):
    return pol(i*a[i] for i in range(1,len(a)))
def mon(i):
    return pol([0]*i+[1])
def div(a,b):
    q=[]
    while len(a)>=len(b):
        c=scale(mon(len(a)-len(b)),a[-1]/b[-1])
        q=add(q,c)
        a=add(a,scale(mul(c,b),-1))
    assert a==[]
    return q
def test_cover():
    # One affine variable, no moving P_i, Q=x^6+s, s=2.
    # F has degree 8 and simple roots. At both cutoffs, compute
    # the boundary space in (4.3) by exact polynomial operations.
    P=pol([1,0,-1])
    Q=add(pol([2]),mon(6))
    G=mul(P,Q)
    def boundary(h):
        b=mul(G,h)
        c0=div(mul(b,der(P)),P)
        c1=div(mul(b,der(Q)),Q)
        ans=add(der(b), scale(add(c0,c1), F(-1,2)))
        assert ans==add(mul(G,der(h)),scale(mul(der(G),h),F(1,2)))
        return ans
    def row(f,b):
        c0=div(mul(b,der(P)),P)
        c1=div(add([1],mul(b,der(Q))),Q)
        return add(mul(b,der(f)),mul(f,add(der(b),scale(add(c0,c1),F(-1,2)))))
    # Conditions P|b*P' and Q|1+b*Q'. Also test a second lift.
    b=scale(add(mon(1),scale(mon(7),-1)),F(1,36))
    b2=add(b,mul(G,pol([2,-5,1])))
    images=[]
    m,delta=1,4
    k0=(2*m+4)*(delta+1)
    B=2*(m+1)*delta+4*delta
    for k in (k0,k0+B):
        t=k+delta-m
        base=[boundary(mon(j)) for j in range(t+2-8)]
        assert [len(col)-1 for col in base]==list(range(7,t+1))
        assert t+1-len(base)==7
        def reduce(a):
            while len(a)>7:
                v=base[len(a)-8];a=add(a,scale(v,-a[-1]/v[-1]))
            return a
        mat=[reduce(row(mon(j),b)) for j in range(7)]
        assert mat==[reduce(row(mon(j),b2)) for j in range(7)]
        images.append(mat)
        print("Degree cutoff %d, boundary rank %d, quotient dimension 7."%(t,len(base)))
    assert images[0]==images[1]
    print("All seven Gauss-Manin derivative rows agree for both lifts and both cutoffs.")

def test_lattice():
    # In a constant row lattice take nabla = z d/dz + z^{-p} J_r
    # with nilpotent Jordan matrix. Represent rows in the frame
    # e_i z^{-ip}, starting at index i=0. A word of length j
    # applied to e_0 has constant coefficients in this frame.
    for r in range(2,16):
        for p in [1,3,10,27]:
            v=[1]+[0]*(r-1)
            for j in range(r):
                assert v[j]==1 and all(x==0 for x in v[j+1:])
                v=[-i*p*x+(v[i-1] if i else 0) for i,x in enumerate(v)]
    print("56 triangular examples attain the r-1 logarithmic word bound.")

def test_arithmetic():
    for i in range(65):
        assert hierarchy_capped(i,1,1<<90)==(1<<16)
    assert hierarchy_capped(0,2,1<<90)==2**81
    assert hierarchy_capped(1,2,1<<90)==1<<90
    assert hierarchy_capped(1,2**20+2,2**1024)==2**1024
    assert affine(1,2,3,1,1,20,2,7)==(26873856,72,8,1)
    assert formula(6,2,2,1)==('L[1](1048582)','(L[1](1048582)+3)*(L[1](1048582)+4)**(1000**5)',2)
    assert formula(*affine(1,2,3,1,1,20,2,7))[0]=='L[1](27922432)'
    assert example(5)==(259,50)
    from period_bounds import quantified
    for a,b,r in [(0,0,0),(1,1,0),(1,1,9),(2,3,100000)]:
        N=a+b+2
        f,raw,h,d=quantified(N,3,a,b,r)
        assert f=='L[1](%d)'%(2**20+N) and raw.count(f)==2
        assert raw.endswith("**(1000**%d)"%(a+b+r+2))
        assert h=="max(%s,%d)"%(f,a+b+r) and d==3
        if not r:assert formula(N,d,a,b)==(f,raw,d)
    s="iterate(L[0],917504,1048582)"
    f,p,d=formula(6,2,2,1,elementary=True)
    assert f==s and p==f"({s}+3)*({s}+4)**(1000**5)" and d==2
    assert quantified(6,2,2,1,0,elementary=True)==(s,p,"max("+s+",3)",2)
    assert formula(*affine(1,2,3,1,1,20,2,7),elementary=True)[0]=="iterate(L[0],917504,27922432)"
    print("Quantified domain formula, including r = 0, passed.")
    # 4(A+3)(H+2) - [2+2(A+2)H] in AH,A,H,1.
    # Encode independent A, H as X, X^3 (degree in A < 3).
    A=mon(1);H=mon(3)
    q=scale(mul(add(A,[3]),add(H,[2])),4)
    rhs=add([2],scale(mul(add(A,[2]),H),2))
    assert add(q,scale(rhs,-1))==pol([22,8,0,8,2])
    # Degree bound for union: (K+3)D - (D+K+2)=(K+2)(D-1).
    assert add(mul(add(A,[3]),H),scale(add(add(H,A),[2]),-1))==mul(add(A,[2]),add(H,[-1]))
    print("Recursion, affine budgets, Legendre example and rescaling arithmetic passed.")

def test_slot_cells():
    # The change x = (1-cos(pi*u))/2 conjugates 4x(1-x) to
    # min(2u, 2-2u) on [0,1]. At 1/2 the two coordinates agree.
    # Count inverse images in the u coordinate using exact fractions.
    for n in range(2,6):
        steps = 2**(n-2)
        points = {F(1,2)}
        for _ in range(steps):
            points = {v for u in points for v in (u/2, 1-u/2)}
        assert len(points)==2**steps
        for u in points:
            for _ in range(steps):
                u=min(2*u,2-2*u)
            assert u==F(1,2)
    print("Cylindrical example passed for two to five slots.")

if __name__=="__main__":
    test_cover()
    test_lattice()
    test_slot_cells()
    test_arithmetic()
