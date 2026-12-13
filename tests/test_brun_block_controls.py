"""Independent source-convention replay; only Python integer operations."""
from itertools import product
from fractions import Fraction
import unittest

cycle=((0,1),(1,2),(2,0))
def image_forward(steps):
    words=[(0,),(1,),(2,)]
    for i,j in steps: words[j]=words[i]+words[j]
    return words

def matrix(words):
    return [[w.count(i) for w in words] for i in range(3)]
def apply(m,x):
    return tuple(sum(a*b for a,b in zip(row,x)) for row in m)
def possible(y,i):
    return min(y)<0<max(y) or min(y)>=0 and y[i]==0
def norm(y):
    return max(map(abs,y))
def literal_edges(x,words):
    z=apply(matrix(words),x)
    for j,w in enumerate(words):
        for k,i in enumerate(w):
            y=tuple(z[t]-w[:k].count(t) for t in range(3))
            if possible(y,i): yield j,k,i,y

class Controls(unittest.TestCase):
    def test_uniform_certificate_coefficients(self):
        w=image_forward(cycle*4); m=matrix(w)
        self.assertEqual(m,[[60,28,41],[41,19,28],[28,13,19]])
        for i,k,d,n,q,C in ((0,1,28,41,6,54),(0,2,13,28,5,30),(1,2,28,41,6,54)):
            self.assertEqual(sum(abs(d*a-n*b) for a,b in zip(m[i],m[k])),q)
            self.assertEqual(max(abs(d*v[:s].count(i)-n*v[:s].count(k)) for v in w for s in range(len(v))),C)
    def test_complete_small_cubes(self):
        w=image_forward(cycle*4)
        for K,expected in ((1,0),(2,0),(3,1)):
            results=[norm(y) for x in product(range(-K,K+1),repeat=3) for _,_,_,y in literal_edges(x,w)]
            self.assertEqual(max(results),expected)
            print(f"K={K}: {len(results)} supported literal occurrences, maximum output radius={max(results)}")
    def test_shorter_block_fails(self):
        w=image_forward(cycle)
        self.assertTrue(any(norm(y)>=2 for x in product(range(-2,3),repeat=3) for _,_,_,y in literal_edges(x,w)))
    def test_half_open_and_rank_increase(self):
        w=image_forward(((1,2),)) # (0,1,12), not documented orientation
        w=image_forward(((2,1),)) # (0,21,2), left Brun
        # Documented witness uses the opposite literal order (0,12,2);
        # fixed label 0 has empty prefix in either convention.
        x=(-2,1,0); y=apply(matrix(w),x)
        self.assertEqual(y,(-2,1,1))
        self.assertEqual(sum(a*b for a,b in zip((1,2,1),x)),0)
        self.assertEqual(sum(y),0)
        def rank(v,j):
            P=sum(max(a,0) for a in v); N=sum(max(-a,0) for a in v)
            return 4*(min(P,N)-(v[j]>0)) + (3 if P>N and v[j]<=0 else 2 if P>N else 1 if v[j]>0 else 0)
        self.assertEqual((rank(x,0),rank(y,0)),(4,8))
        self.assertFalse(possible((1,0,0),0))
        self.assertFalse(possible((-1,0,0),1))
        self.assertTrue(possible((0,0,0),0))
    def test_direct_row_oracle(self):
        w=image_forward(cycle*4); m=matrix(w)
        for u in ((1,1,1),(1,4,7),(9,2,1),(2,3,5)):
            upper=[sum(u[i]*m[i][j] for i in range(3)) for j in range(3)]
            for x in product(range(-2,3),repeat=3):
                h=sum(a*b for a,b in zip(upper,x))
                for j,v in enumerate(w):
                    if not 0<=h<upper[j]: continue
                    ends=[0]
                    for i in v:ends.append(ends[-1]+u[i])
                    hits=[k for k in range(len(v)) if ends[k]<=h<ends[k+1]]
                    self.assertEqual(len(hits),1)
                    k=hits[0]
                    y=tuple(a-v[:k].count(i) for i,a in enumerate(apply(m,x)))
                    self.assertEqual(norm(y),0)
    def test_missing_prefix_mutation(self):
        w=image_forward(cycle*4)
        # A producer-supplied list deleting occurrences cannot be authoritative.
        self.assertEqual(sum(map(len,w)),277)
        forged=w.copy(); forged[0]=forged[0][:-1]
        self.assertNotEqual(matrix(forged),matrix(w))
        self.assertNotEqual(sum(map(len,forged)),277)
if __name__=='__main__': unittest.main()
