"""Independent exact signed-mass cone and literal mixed-cylinder oracle."""
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, permutations, product

from . import arnoux_rauzy, compose_all, incidence
from .ar4_dual import ar_prefix_data, direct_ancestor, radius_bound, _slab_faces


@lru_cache(maxsize=5)
def mass_certificate(d):
    if not 2 <= d <= 6:
        raise ValueError("permutation domain is restricted to dimensions 2..6")
    shift = arnoux_rauzy(d)
    standard = compose_all(shift, tuple(range(d)))
    columns = tuple(zip(*incidence(standard)))
    # All normalized swap vectors have positive mass 1. Their negatives
    # have equal projected mass, so enumerate unordered letter pairs.
    swaps = [tuple(x-y for x,y in zip(columns[i], columns[j]))
             for i,j in combinations(range(d), 2)]
    prefixes = []
    for img in standard:
        p = [0]*d
        for a in img:
            prefixes.append(tuple(p))
            p[a] += 1
    theta = digit = Fraction(0)
    ops = digits = 0
    for order in permutations(range(d)):
        next_cols = zip(*incidence(compose_all(shift, order)))
        for right in next_cols:
            c = tuple(sum(a*b for a,b in zip(row,right)) for row in zip(*columns))
            n = sum(c)
            for v in swaps:
                total = sum(v)
                p = sum(max(0,n*a-total*b) for a,b in zip(v,c))
                if p*theta.denominator > theta.numerator*n:
                    theta = Fraction(p,n)
                ops += 1
            for v in prefixes:
                total = sum(v)
                p = sum(max(0,n*a-total*b) for a,b in zip(v,c))
                if p*digit.denominator > digit.numerator*n:
                    digit = Fraction(p,n)
                digits += 1
    if theta >= 1:
        raise ValueError("no contraction certificate")
    C = 4*digit/(1-theta)
    return theta,digit,ops,digits,C.numerator//C.denominator


@lru_cache(maxsize=8)
def permutation_capture(word, center, target, *, grid_cap=1000000, face_cap=2000000):
    if (not word or len(word)%4 or
            any(set(word[k:k+4]) != set(range(4)) for k in range(0,len(word),4)) or
            len(center)!=4 or not 0<=target<4 or min(grid_cap,face_cap)<=0):
        raise ValueError("invalid permutation capture")
    row = ar_prefix_data(4,word)[1][-1]
    height = sum(a*b for a,b in zip(row,center))
    if not 0<=height<max(row):
        raise ValueError("center outside slab")
    R=radius_bound(row,mass_certificate(4)[4])
    if (2*R+1)**3>grid_cap:
        raise ValueError("grid cap exceeded")
    faces=failures=0
    for x,j in _slab_faces(row,center,R):
        faces+=1
        if faces>face_cap:
            raise ValueError("face cap exceeded")
        if direct_ancestor(4,word,x,j)!=((0,0,0,0),target):
            failures+=1
    if not faces:
        raise ValueError("empty domain")
    return R,faces,failures


def ratio_slab_possible(x, j):
    """Necessary slab filter for a positive row with max/min <= 2."""
    p = sum(a for a in x if a>0)
    n = -sum(a for a in x if a<0)
    if 2*p<n:
        return False
    # Minimum of u(x-e_j) with u/m in [1,2]^d must be negative.
    return p-(x[j]>0) < 2*(n+(x[j]<=0))


def _orbit(x,j):
    return (x[j],*sorted(x[:j]+x[j+1:]))


@lru_cache(maxsize=1)
def carrier_certificate():
    """Complete conservative labelled radius-10 graph up to relabeling."""
    d=4
    R=10
    sigma = compose_all(arnoux_rauzy(d), tuple(range(d)))
    M = incidence(sigma)
    prefixes = []
    for img in sigma:
        p = [0]*d
        vals = []
        for i in img:
            vals.append((tuple(p),i))
            p[i]+=1
        prefixes.append(vals)
    graph = {}
    states = edges = 0
    for y in product(range(-R,R+1),repeat=d):
        z = tuple(sum(a*b for a,b in zip(row,y)) for row in M)
        for j in range(d):
            if not ratio_slab_possible(y,j):
                continue
            states+=1
            out = graph.setdefault(_orbit(y,j),set())
            for p,i in prefixes[j]:
                x = tuple(a-b for a,b in zip(z,p))
                if any(abs(a)>R for a in x) or not ratio_slab_possible(x,i):
                    continue
                edges+=1
                out.add(_orbit(x,i))
    zero=(0,)*d
    if graph.get(zero)!={zero}:
        raise ValueError("origin is not absorbing")
    if any(v not in graph for vs in graph.values() for v in vs):
        raise ValueError("edge target outside domain")
    return states,len(graph),edges,strict_erosion(graph,zero,8)


def strict_erosion(graph, zero, rounds):
    if rounds < 0 or zero not in graph or graph[zero] != {zero}:
        raise ValueError("invalid absorbing graph")
    if any(v not in graph for vs in graph.values() for v in vs):
        raise ValueError("edge outside domain")
    red=set(graph)-{zero}
    counts=[len(red)]
    for _ in range(rounds):
        red={u for u in red if graph[u]&red}
        counts.append(len(red))
    return tuple(counts)


def _signed_vectors(d, budget):
    """Enumerate all vectors of signed mass min(P,N)<=B, max<=2B+1."""
    R=2*budget+1
    def walk(xs, p, n):
        if len(xs)==d:
            yield tuple(xs)
            return
        for a in range(n-R,R-p+1):
            P=p+max(a,0)
            N=n+max(-a,0)
            if min(P,N)<=budget:
                yield from walk((*xs,a),P,N)
    return walk((),0,0)


def _small_mass(x, budget):
    p=sum(a for a in x if a>0)
    n=-sum(a for a in x if a<0)
    return min(p,n)<=budget and max(p,n)<=2*budget+1


@lru_cache(maxsize=2)
def signed_carrier(d):
    if d not in (4,5):
        raise ValueError("signed carrier only certified for d=4,5")
    theta,digit,*_=mass_certificate(d)
    budget=(digit/(1-theta)).numerator//(digit/(1-theta)).denominator+1
    sigma=compose_all(arnoux_rauzy(d),tuple(range(d)))
    M=incidence(sigma)
    if any(min(row)<=0 or max(row)>2*min(row) for row in M):
        raise ValueError("length ratio not bounded by two")
    prefixes=[]
    for img in sigma:
        p=[0]*d
        path=[]
        for i in img:
            path.append((tuple(p),i))
            p[i]+=1
        prefixes.append(path)
    graph={}
    states=edges=0
    for y in _signed_vectors(d,budget):
        z=tuple(sum(a*b for a,b in zip(row,y)) for row in M)
        for j in range(d):
            if not ratio_slab_possible(y,j):
                continue
            states+=1
            out=graph.setdefault(_orbit(y,j),set())
            for p,i in prefixes[j]:
                x=tuple(a-b for a,b in zip(z,p))
                if _small_mass(x,budget) and ratio_slab_possible(x,i):
                    edges+=1
                    out.add(_orbit(x,i))
    return states,len(graph),edges,strict_erosion(graph,(0,)*d,9)
