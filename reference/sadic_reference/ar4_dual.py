"""Independent exact reference for a d=4 variable-directive dual certificate.

The dual ancestor oracle directly reads the prefix of the whole composite via
hierarchical word indices, not the canonical stepwise face map. Positive-row
slab membership is half-open. The fixed certificate has 32 elementary labels
and no materialized supertile of billion-letter size.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product, permutations
from . import arnoux_rauzy, compose_all, incidence, apply

BLOCKS = ((0,1,2,3),(0,1,3,2))

def _cols(m): return tuple(zip(*m))
def _mv(m,x): return tuple(sum(a*b for a,b in zip(row,x)) for row in m)
def _unit(d,j): return tuple(int(i==j) for i in range(d))
def _dot(a,b): return sum(x*y for x,y in zip(a,b))
def _projection(f,x):
    return tuple(v-sum(x)*a for v,a in zip(x,f))
def _norm(v): return max(map(abs,v))

@lru_cache(maxsize=None)
def balance_certificate():
    shift=arnoux_rauzy(4)
    theta=digit=Fraction(0)
    operator_cases=prefix_cases=0
    vertices=tuple(sorted(set(permutations((1,1,-1,-1)))))
    for w,nxt in product(BLOCKS,repeat=2):
        sigma=compose_all(shift,w)
        M=incidence(sigma)
        N=incidence(compose_all(shift,nxt))
        for col in _cols(N):
            p=_mv(M,col);s=sum(p)
            f=tuple(Fraction(x,s) for x in p)
            for v in vertices:
                theta=max(theta,_norm(_projection(f,_mv(M,v))))
                operator_cases+=1
            for img in sigma:
                p=[0]*4
                for a in img:
                    digit=max(digit,_norm(_projection(f,p)))
                    prefix_cases+=1
                    p[a]+=1
    return theta,digit,operator_cases,prefix_cases

@lru_cache(maxsize=None)
def ar_prefix_data(d,word):
    if d < 2 or any(a<0 or a>=d for a in word):
        raise ValueError("invalid AR directive")
    cols=tuple(_unit(d,j) for j in range(d))
    all_cols=[cols];rows=[tuple(map(sum,cols))]
    for s in word:
        cols=tuple(v if j==s else tuple(a+b for a,b in zip(v,cols[s]))
                   for j,v in enumerate(cols))
        all_cols.append(cols);rows.append(tuple(map(sum,cols)))
    return tuple(all_cols),tuple(rows)

def _prefix_at(word,cols,rows,j,r):
    p=[0]*len(rows[0]);a=j
    for k in range(len(word)-1,-1,-1):
        s=word[k]
        if a!=s and r>=rows[k][a]:
            r-=rows[k][a]
            for i,v in enumerate(cols[k][a]):
                p[i]+=v
            a=s
    if r!=0:
        raise ValueError("incorrect occurrence residual")
    return p,a

def direct_ancestor(d,word,y,j):
    cs,rs=ar_prefix_data(d,word)
    if len(y)!=d or not 0<=j<d:
        raise ValueError("invalid face")
    r=_dot(rs[-1],y)
    if not 0<=r<rs[-1][j]:
        raise ValueError("outside the half-open slab")
    p,a=_prefix_at(word,cs,rs,j,r)
    x=tuple(sum(col[i]*v for col,v in zip(cs[-1],y))-p[i] for i in range(d))
    if sum(x)!=0:
        raise ValueError("ancestor not in base hyperplane")
    return x,a

def projective_bound(row,C):
    if C<0 or len(row)<2 or min(row)<=0:
        raise ValueError("invalid length ratio or balance")
    H=(len(row)//2)*C
    R=Fraction(max(row),min(row))
    return C+R+H*(R-1)

def radius_bound(row,C):
    b=projective_bound(row,C)
    return (b.numerator+b.denominator-1)//b.denominator+1

def _slab_faces(row,center,R):
    d=len(row);m=max(range(d),key=lambda j:row[j]);other=[j for j in range(d) if j!=m]
    for dy in product(range(-R,R+1),repeat=d-1):
        y=list(center)
        for j,t in zip(other,dy):y[j]+=t
        h=sum(row[j]*y[j] for j in other)
        for j in range(d):
            lo=(-h+row[m]-1)//row[m]
            hi=(row[j]-1-h)//row[m]
            for v in range(max(lo,center[m]-R),min(hi,center[m]+R)+1):
                y[m]=v
                yield tuple(y),j

@lru_cache(maxsize=None)
def capture_certificate():
    word=(0,1,2,3)*8
    row=ar_prefix_data(4,word)[1][-1]
    center=(267,-361,657,-867)
    R=radius_bound(row,12)
    faces=failures=0
    for y,j in _slab_faces(row,center,R):
        faces+=1
        if direct_ancestor(4,word,y,j)!=((0,0,0,0),1):
            failures+=1
    return faces,failures
