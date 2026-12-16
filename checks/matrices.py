"""Finite numerical diagnostics, not proofs. Tested with NumPy 2.3.5.
Traces are normalized throughout, including on the empty retained set.
"""
import itertools
import numpy as np

def require(test):
    if not test:
        raise ArithmeticError("numerical check failed")

def close(a,b):
    require(np.allclose(a,b,rtol=3e-8,atol=4e-10))

def tr(x):
    return np.trace(x).real/len(x)

def eig(x):
    close(x,x.conj().T)
    u,v=np.linalg.eigh(x)
    require(u.min()>-1e-10)
    return np.maximum(u,0.),v

def power(x,p):
    z,u=eig(x)
    return (u*z**p)@u.conj().T

def kron(xs):
    y=np.eye(1)
    for x in xs:
        y=np.kron(y,x)
    return y

def marginal(x,n,j):
    a=x.reshape([2]*(2*n))
    m=n
    for k in reversed(range(n)):
        if k not in j:
            a=np.trace(a,axis1=k,axis2=k+m)/2
            m-=1
    return a.reshape(2**m,2**m)

def patterns(n):
    for r in range(n+1):
        yield from itertools.combinations(range(n),r)

def output(x,n,r,q):
    return sum(r**len(j)*(1-r)**(n-len(j))*tr(power(marginal(x,n,j),q))
               for j in patterns(n))

def dtrace(x,y,p):
    return tr(power(x,p)-power(y,p)-p*power(y,p-1)@(x-y))

def row_test(x,y,p,L):
    t,u=eig(x)
    b,v=eig(y)
    w=abs(u.conj().T@v)**2
    rows=t**p-p*t*(w@(b**(p-1)))+(p-1)*(w@(b**p))
    close(rows.mean(),dtrace(x,y,p))
    m=max(2,p)
    large=t>L*np.maximum(1,(w@(b**m))**(1/m))
    j=np.sum(t[large]**p)/len(t)
    cost=rows[large].sum()/len(t)
    require((1-p*L**(1-p))*j-1e-9<=cost<=(1+(p-1)/L**p)*j+1e-9)
    h=(u*(t*large))@u.conj().T
    close(tr(power(h,p)),j)
    return h,int(large.sum())

def gauss(rng,m):
    x=rng.standard_normal((m,m))+1j*rng.standard_normal((m,m))
    return x@x.conj().T

def density(rng,m):
    x=gauss(rng,m)
    return x/tr(x)

def run():
    rng=np.random.default_rng(267482)
    rows=0
    erasures=0
    exterior=0
    triples=0
    n=3
    m=2**n
    settings=[(1.3,1.7),(1.5,2.),(1.6,3.5),(2.,6.),(3.,6.),(3.,8.)]
    for p,q in settings:
        r=(p-1)/(q-1)
        for trial in range(12):
            t=(.08,.22,.5)[trial%3]
            x=(1-t)*np.eye(m)+t*density(rng,m)
            P=[marginal(x,n,(i,)) for i in range(n)]
            product=kron(P)
            W=x-product
            for i in range(n):
                close(marginal(W,n,(i,)),np.zeros((2,2)))
            require(np.linalg.norm(x@product-product@x)>1e-10)
            B=dtrace(x,product,p)
            require(B>0)
            h,count=row_test(x,product,p,3)
            require(count==0)
            grad1=kron([tr(power(a,p))**(q/p-1)*power(a,p-1) for a in P])
            grad2=kron([r*power(a,q-1)+(1-r)*np.eye(2) for a in P])
            v=output(product,n,r,q)
            out=output(x,n,r,q)
            gapP=tr(power(product,p))**(q/p)-v
            gap=tr(power(x,p))**(q/p)-out
            require(gap>0)
            close(v,np.prod([r*tr(power(a,q))+(1-r) for a in P]))
            rem=energy=0.
            for j in patterns(n):
                weight=r**len(j)*(1-r)**(n-len(j))
                rem+=weight*dtrace(marginal(x,n,j),marginal(product,n,j),q)
                energy+=weight*tr(marginal(W,n,j)@marginal(W,n,j))
            close(out-v,q*tr(grad2@W)+rem)
            close(grad1,tr(power(product,p))**(q/p-1)*power(product,p-1))
            require(energy<=r*r*tr(W@W)+1e-10)
            require(gap+1e-9>=gapP+q*tr((grad1-grad2)@W)+(q/p)*B-rem)
            erasures+=1

            y=.6*np.eye(m)+.4*density(rng,m)
            vec=rng.normal(size=m)+1j*rng.normal(size=m)
            x=.12*np.eye(m)+.88*m*np.outer(vec,vec.conj())/np.vdot(vec,vec).real
            h,count=row_test(x,y,p,3.)
            require(count==1)
            rows+=count
            R=x-y-h
            close(x,y+R+h)
            for j in patterns(n):
                c=marginal(x-h,n,j)
                z=marginal(h,n,j)
                v=marginal(y,n,j)
                close(dtrace(c+z,v,q),dtrace(c,v,q)+dtrace(c+z,c,q)+
                      q*tr((power(c,q-1)-power(v,q-1))@z))
                if q<=2:
                    require(dtrace(c+z,c,q)<=tr(power(z,q))+1e-9)
                triples+=1

    for q in [1.01,1.1,1.5,1.9,1.99]:
        for j in range(16):
            c,z=density(rng,5),density(rng,5)
            require(dtrace(c+z,c,q)<=tr(power(z,q))+1e-9)
            exterior+=1
    print(f'{erasures} noncommuting inputs at the correlation boundary.')
    print(f'{rows} selected high eigenvalues in separate row tests.')
    print(f'{triples} retained-set remainder identities.')
    print(f'{exterior} additional subquadratic positive increments.')
    print('Floating-point diagnostics completed. These tests do not prove asymptotic claims.')

if __name__=='__main__':
    run()
