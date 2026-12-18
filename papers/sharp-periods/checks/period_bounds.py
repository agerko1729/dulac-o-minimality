"""Period graph bounds from the revised manuscript. Standard-library Python.

The output is an exact expression for a uniform bound. L[i] means the
i-th FUNCTION in the recurrence printed below. No period is evaluated.
"""
import argparse
from math import comb

# Lemma 4.5. All general entry points delegate to formula().
INDEX = 1
FIXED_ITERATES = 917504
FLOOR = 1 << 20

def hierarchy_capped(i,t,limit):
    """Return min(L_i(t),limit) without allocating integers beyond the cap."""
    if i<0 or t<1 or limit<1:raise ValueError("positive t and cap, nonnegative i required")
    # All L_i grow at least as fast as L_0 for t >= 1.
    if t>=limit or (t+1)**4 >= (limit-1).bit_length():return limit
    if i==0:return min(limit,1<<((t+1)**4))
    y=t
    for unused in range(t):
        y=hierarchy_capped(i-1,y,limit)
        if y==limit:break
    return y

def affine(h,L,dx,b,k,skeleton,dt,domain):
    if min(h,L,dx,b,k,skeleton,dt,domain)<0:raise ValueError("negative input")
    a=L*comb(h+dx,h)
    N=16*(skeleton+b+h+a+dx+k+2)**4
    D=1+domain+2*a*(dt+2)
    return N,D,a,b

def formula(N,D,a,b,*,elementary=False):
    if a<0 or b<0 or N<a+b+2 or D<1:raise ValueError("need a,b >= 0, N >= a+b+2 and D >= 1")
    F=(f"iterate(L[0],{FIXED_ITERATES},{FLOOR+N})" if elementary
       else f"L[{INDEX}]({FLOOR+N})")
    return F,"("+F+"+3)*("+F+"+"+str(D+2)+")**(1000**"+str(a+b+2)+")",D

def quantified(N,D,a,b,r,*,elementary=False):
    """D counts distinct polynomials after renaming. r bounds each prefix."""
    if r < 0:raise ValueError("negative number of bound variables")
    F,_,_=formula(N,D,a,b,elementary=elementary)
    H="1000**"+str(a+b+r+2)
    return F,"("+F+"+3)*("+F+"+"+str(D+2)+")**("+H+")","max("+F+","+str(a+b+r)+")",D

def example(d):
    if d<1:raise ValueError("choose d >= 1")
    return 259,4*d+30

def main():
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest="cmd",required=True)
    fields={"template":("N","D","a","b"),"quantified":("N","D","a","b","r"),"elliptic":("d",),
            "affine":("h","L","dx","b","k","skeleton","dt","domain")}
    for cmd,names in fields.items():
        q=sub.add_parser(cmd)
        if cmd!="elliptic":
            q.add_argument("--elementary",action="store_true",
                           help="use the fixed number of L[0] iterations in Lemma 4.5")
        for n in names:q.add_argument(n,type=int)
    args=p.parse_args();v=[getattr(args,n) for n in fields[args.cmd]]
    if args.cmd=="elliptic":
        print("Direct (format,degree) bound in both filtrations",example(*v));return
    if args.cmd=="affine":v=affine(*v)
    print("L[0](t) = 2**((t+1)**4). L[i+1](t) = t iterations of L[i] starting at t.")
    if args.elementary: print("iterate(f,k,t) applies f exactly k times starting at t.")
    if args.cmd=="quantified":
        F,raw,Fnew,d=quantified(*v,elementary=args.elementary)
        print("Before rescaling, format <=",F,"and degree <=",raw)
        print("After rescaling, format <=",Fnew,"and degree <=",d)
        return
    print("N = %d, D = %d, a = %d, b = %d"%tuple(v))
    f,dp,d=formula(*v,elementary=args.elementary)
    print("Uniform format <=",f)
    print("Before rescaling, degree <=",dp)
    print("After rescaling, degree <=",d)

if __name__=="__main__":main()
