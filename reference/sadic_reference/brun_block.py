"""Independent forward literal word oracle for the fixed three-letter block."""
from itertools import product

def certificate(k):
    if k not in (1,2,3):
        raise ValueError("small cube must be 1..3")
    words=[(0,),(1,),(2,)]
    for i,j in ((0,1),(1,2),(2,0))*4:
        words[j]=words[i]+words[j]
    m=[[v.count(i) for v in words] for i in range(3)]
    assert m==[[60,28,41],[41,19,28],[28,13,19]]
    prefixes=[(tuple(v[:s].count(t) for t in range(3)),v[s])
              for v in words for s in range(len(v))]
    bounds=[max(abs(d*p[i]-n*p[j]) for p,_ in prefixes)
            for i,j,d,n in ((0,1,28,41),(0,2,13,28),(1,2,28,41))]
    count=radius=0
    for x in product(range(-k,k+1),repeat=3):
        z=[sum(a*b for a,b in zip(row,x)) for row in m]
        for p,i in prefixes:
            y=[a-b for a,b in zip(z,p)]
            if min(y)<0<max(y) or min(y)>=0 and y[i]==0:
                count+=1
                radius=max(radius,max(map(abs,y)))
    return len(prefixes),*bounds,count,radius

def window_certificate():
    pairs=[(i,j) for i in range(3) for j in range(3) if i!=j]
    b=((0,1),(1,2),(2,0))*4
    accepted=0
    for position in range(6):
        for gap in pairs:
            w=b*position+(gap,)+b*(5-position)
            if all(a==c or a[1]==c[0] for a,c in zip(w,w[1:])):
                accepted+=1
    return accepted,36-accepted,3*4**5,5**5
