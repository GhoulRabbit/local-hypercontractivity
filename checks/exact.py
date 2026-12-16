"""Exact checks for the erasure example. Python 3, standard library only.
Only integers and fractions are used in the certificates. The decimal
intervals printed below are outward bounds, not floating point estimates.
"""
from fractions import Fraction as F
from math import comb
from itertools import product

def require(condition):
    if not condition:
        raise ArithmeticError("failed inequality")

def value(P, x):
    s=F(0)
    for c in reversed(P):
        s=s*x+c
    return s

def log_bounds(x):
    # 1 <= x < 5 here. First round outwards to avoid large denominators.
    require(1<=x<5)
    den=10**22
    a=(x.numerator*den)//x.denominator
    z=(F(a,den)-1)/(F(a,den)+1)
    w=(F(a+1,den)-1)/(F(a+1,den)+1)
    n=48
    def partial(t):
        return 2*sum(t**(2*i+1)/(2*i+1) for i in range(n))
    return partial(z), partial(w)+2*w**(2*n+1)/((2*n+1)*(1-w*w))

def check_inside(name,low,high,left,right):
    require(F(left)<low<=high<F(right))
    print(left,"<",name,"<",right)

def changes(seq):
    s=[x>0 for x in seq if x]
    return sum(a!=b for a,b in zip(s,s[1:]))

Y=[F(1),F('1.485'),F('1.485'),F('0.099')]
def bit(b,degree=48):
    M=[F(1)]
    for i in range(1,degree+1):
        M.append(M[-1]*(b-2*i+2)*(b-2*i+1)/(2*i)/(2*i-1))
    require(min(M)>0)
    H=[sum(Y[j]*M[k+1-j]*(6*(k+1-j)-b*j)
           for j in range(4) if 0<=k+1-j<=degree)
       for k in range(degree+3)]
    return M,H

def threshold():
    lo=F("1.536823904")
    hi=F("1.536823905")
    M,H=bit(lo)
    x=F("0.523207836")
    # For 1<b<2 all even coefficients after the first are decreasing.
    upper=value(M,x)+M[-1]*x**len(M)/(1-x)
    fail=6*log_bounds(upper)[1]-lo*log_bounds(value(Y,x))[0]
    require(fail<-F(1,10**11))
    M,H=bit(hi)
    require(changes(H)==2 and H[0]>0 and value(H,F(1,4))<0)
    # Isolate the last positive root of 6M'Y-bMY'.
    a,c=F("0.523207842317681"),F("0.523207842317682")
    require(value(H,a)<0<value(H,c))
    check_inside("last derivative root at b+",a,c,"0.52320784231768","0.52320784231769")
    margin=6*log_bounds(value(M,a))[0]-hi*log_bounds(value(Y,c))[1]
    require(margin>F(1,10**12))
    print("At b- the true log difference is below -10^-11.")
    print("At b+ the truncated log difference at its interior minimum exceeds 10^-12.")
    print("1.536823904 < b0 < 1.536823905")
    s=lambda b:F(9,2)*b/(6-b)
    check_inside("s0",s(lo),s(hi),"1.549503631","1.549503633")

def rate():
    # x=t^2=4u/(1+u)^2, m_{3/2}^4=(1+3u)^4/(1+u)^6.
    P=[sum(1000*Y[j]*4**j*comb(6-2*j,i-j)
           for j in range(min(3,i)+1)) for i in range(7)]
    require(P==[1000,11940,62520,109496,62520,11940,1000])
    H=[(k+1)*(P+[0])[k+1]+(3*k-12)*P[k] for k in range(7)]
    require(changes(H)==3 and H[0]<0<value(H,F(1,10)))
    require(value(H,F(1,2))<0 and value(H,F(1))==0)
    a,c=F("0.27637353062815"),F("0.27637353062816")
    require(value(H,a)>0>value(H,c))
    check_inside("maximizing u",a,c,"0.2763735306281","0.2763735306282")
    rmin=value(P,a)/(1000*(1+3*c)**4)
    rmax=value(P,c)/(1000*(1+3*a)**4)
    require(rmin>max(F(1),F(4069,4000)))
    check_inside("decay exponent at s=p",
                 F(2,9)*log_bounds(rmin)[0],F(2,9)*log_bounds(rmax)[1],
                 "0.0111818988","0.0111818989")

def witness():
    nu=value(Y,F(16,25))
    m2=F(14,5)**2/5  # square of m_{3/2}(4/5)
    r=nu/m2**2
    require(r==F(5048063,4802000))
    require(5048063**2000>2**143*4802000**2000)
    require((11*F(5,2)**2)**2 < 2**15)
    print("Explicit example: R^1000 * 2^(-135/2) > 16, with R=5048063/4802000.")

def choose(v,k):
    c=F(1)
    for i in range(k):
        c*=F(v-i,i+1)
    return c

def gap_coefficients(p,q):
    c=q/p
    r=(p-1)/(q-1)
    a,b,d=[choose(p,j) for j in [2,4,6]]
    return (c*a-r*choose(q,2),
            c*b+choose(c,2)*a*a-r*choose(q,4),
            c*d+2*choose(c,2)*a*b+choose(c,3)*a**3-r*choose(q,6))

def coefficients():
    # At degrees 2,4 every p in the denominator from choose(q/p,k)
    # cancels against one factor of p from each of k binomials.
    # The factor q-1 cancels as well. Degree <=4 in each variable.
    # At degree 6 substitution q=2p+2 gives a polynomial of degree <=6.
    for i,j in product(range(5),repeat=2):
        p,q=F(8+i,7),F(17+j,7)
        x,y,_=gap_coefficients(p,q)
        require(x==0 and y==q*(p-1)*(q-p)*(2*p+2-q)/24)
    for i in range(7):
        p=F(9+i,8)
        _,y,z=gap_coefficients(p,2*p+2)
        require(y==0 and z==p*(p-1)*(p+1)**2*(p+2)/90)
    print("One-bit Taylor identities: quadratic, quartic and endpoint sextic by polynomial interpolation.")

if __name__=='__main__':
    threshold()
    rate()
    witness()
    coefficients()
