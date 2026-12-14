"""Exact independent projected-mass certificate for fixed left-Brun B."""
from fractions import Fraction

def projected_mass(v, c):
    den=sum(c)
    if min(c)<=0:
        raise ValueError("positive column required")
    return sum(max(0,Fraction(den*x-y*sum(v),den)) for x,y in zip(v,c))

def spectral_certificate():
    words=[(0,),(1,),(2,)]
    for i,j in ((0,1),(1,2),(2,0))*4:
        words[j]=words[i]+words[j]
    cols=[tuple(w.count(i) for i in range(3)) for w in words]
    assert cols==[(60,41,28),(28,19,13),(41,28,19)]
    assert {w[0] for w in words}=={0}
    swaps=[tuple(a-b for a,b in zip(c,d)) for c in cols for d in cols]
    prefixes=[tuple(w[:k].count(i) for i in range(3))
              for w in words for k in range(len(w))]
    theta=max(projected_mass(v,c) for c in cols for v in swaps)
    digit=max(projected_mass(v,c) for c in cols for v in prefixes)
    q=3*theta**5
    return theta.numerator,theta.denominator,digit.numerator,digit.denominator,len(cols)*len(swaps),len(cols)*len(prefixes),q.numerator,q.denominator,18
