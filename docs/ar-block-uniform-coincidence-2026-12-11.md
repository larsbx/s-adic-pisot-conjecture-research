# Uniform coincidence for the 012/021 Arnoux–Rauzy block family

**Status:** repository proof with a complete finite certificate as its
arithmetic input; acceptance requires the canonical Mojo replay and
independent exact oracle agreement. Scope is all concatenations of the
two specified blocks, not arbitrary Arnoux–Rauzy or S-adic directives.
No new spectrum or Lean claim.

## Main result

Let A = {0,1,2} and alpha_i(i)=i, alpha_i(j)=ji for j different from i.
Let sigma be **any** infinite concatenation of the directive blocks
012 and 021, with no assumption on the binary sequence selecting the
blocks. This includes the Thue–Morse directive from the bounded-anchor
note and nonrecurrent block selections.

For every upper level N, every swap seed (ab,ba) at that level, and every
positive-interior overlap at depth k >= 12 of the pair inflated down
to depth k, there is a labelled common child tile at depth k-12, with
**full integral starting-offset zero**. The children are actual literal
occurrences in the composite of those 12 directive steps. In particular,
with D_N defined by full prefix-Parikh tags as in the
[transfer note](best-peres-sadic-transfer-2026-12-11.md),
```
D_N / |Phi_[0,N)(ab)| <= (1 - 3/57344)^floor(N/12).
```
This certifies uniform matching on an infinite nonstationary directive
family by a finite arithmetic test; it is independent of BP1/BP2.

The proof is the following universal coverage reduction plus the complete
finite-window census. It does not assert that the normalized bound is
optimal, that twelve is the least actual matching depth, that every
S-adic balanced-pair object is finite, or that the resulting coincidence
predicate is the exact BST19 geometric-coincidence hypothesis.

## 1. Uniform balance and length ratio

The [original BST19 published text](https://www.numdam.org/article/AIF_2019__69_3_1347_0.pdf),
Proposition 9.3, is already gated (October literature gate §7). Every
letter occurs in every complete block and there are no adjacent equal
letters, even across block seams (each block ends in 1 or 2, and begins
with 0). Its hypotheses hold with h=1, so every tail language is
3-balanced. The swap-walk bound Lemma S of T1 gives

```
Delta(p) = pi(U[:p]) - pi(V[:p]),
sum(Delta(p)) = 0,  ||Delta(p)||_infty <= 3.
```

The length row ell^k = 1^T M_[0,k) has coordinate ratio at most R=7/3
for every k. For k=0,1,2 check the actual length rows. Otherwise k=3m+r,
0<=r<3, m>=1, and the prefix product ends in a completed block and
the first r entries of the next. Every completed 012 or 021 product is
positive, so the current row is wB with w positive and B one of the
finitely many terminal matrices of lengths 3,4,5. Lemma P of T1 bounds
the coordinate ratio by the maximum row ratio of B. The exact finite
range check in both implementations confirms R=7/3.

## 2. Sharpened finite offset domain

Write p and q for the two tile indices, top label i and bottom label j,
and v = pi(V[:q]) - pi(U[:p]) (bottom start minus top start).
Their geometric starting coordinates differ by ell v, and a positive
interior overlap gives -ell_j < ell v < ell_i.

In three coordinates, a vector with sum zero and each entry between
-3 and 3 has both its positive and negative masses at most 3: one of
those masses has at most one nonzero summand. Consequently

```
|ell Delta(p)| <= 3 (ell_max - ell_min).
```

The bottom vertex at index p is therefore within that distance of the
top vertex at p. The difference between the two actual overlapping
starts has magnitude strictly less than ell_max. Counting the intervening
bottom letters, each of length at least ell_min, gives

```
|q-p| < R + 3(R-1) = 19/3,
hence |sum(v)| = |q-p| <= 6.
```

If q>=p, v is a nonnegative Parikh column (the intervening word) minus
Delta(p); its total negative mass is at most 3. If q<=p, v is minus a
nonnegative Parikh column minus Delta(p); its total positive mass is at
most 3. Thus all actual offsets are in the following integer set:

```
V = { v in [-9,9]^3 :
      |sum v| <= 6 and
      ((sum v >= 0 and negative_mass(v) <= 3) or
       (sum v <= 0 and positive_mass(v) <= 3)) }.
```

The coordinate box follows because the opposite mass is at most 6+3.
The two sign cases agree when the sum is zero. The set has 1,013 members.
There is no assumption that every member is an actual offset.

## 3. Complete window and cone coverage

A length-J window for J=11 or 12 starts at one of three phases and is
contained in five consecutive 3-letter blocks. Enumerate all 32 binary
choices of five blocks and the three phase starts, extract J letters,
deduplicate and lexicographically order. This covers every window of
every infinite block selection, without relying on a finite sample of
Thue–Morse. There are 48 windows at J=11 and 64 at J=12.

For actual B=Phi_[k-J,k), write M=M_B, z=Mv, u=ell^(k-J)>0; ell^k=uM.
Positivity of the overlapping parents implies the two inequalities

```
u (z + M e_j) > 0,    u (M e_i - z) > 0.
```

Hence each vector x=z+Me_j and y=Me_i-z has a positive coordinate.
Discard only cases that violate this necessary condition. Both vectors
sum coordinatewise to the positive vector M(e_i+e_j), because the
window contains all three AR maps. In this setting the necessary test
also characterizes positive-row feasibility: if no coordinate pair
(x_a,y_a) is already positive in both entries, choose coordinates
a,b with x_a>0 and y_b>0. Then y_a<=0 and x_b<=0 and
x_a y_b > x_b y_a by the positivity of x_a+y_a and x_b+y_b.
There is a positive mixture of those pairs with both coordinates
positive, and a sufficiently small positive perturbation gives
strictly positive weights on all three coordinates. Conversely any
such mixture entails the necessary coordinate test.

The canonical kernel uses the necessary test; the independent oracle
uses the two-coordinate determinant test for the strict cone. This
coincidence of the finite domains is checked per window. Neither
method assumes that an arbitrary positive row is an actual earlier
directive length row; this is a conservative over-approximation.

## 4. Finite witness result

For each retained (window,i,j,v), compute the *literal* images B(i),
B(j), their prefix Parikh columns and their labels. Search their
original child ordinals r,s for

```
B(i)[r] = B(j)[s],
M v + pi(B(j)[:s]) = pi(B(i)[:r]).
```

The canonical implementation uses an injective integral key on full
prefix coordinates, label and image, with original ordinals as values.
The oracle uses tuple-valued full tags. Both recheck the occurrence
labels and coordinate equality at each selected witness. They count
all cases rather than stopping at a selected success; no capped search
is accepted. The per-window candidate/failure counts and sums of the
deterministically selected original ordinals are cross-checked.

| J | Complete windows | Cone-feasible cases | Without witness |
|---|---:|---:|---:|
| 11 | 48 | 48,456 | 12 |
| 12 | 64 | 65,376 | 0 |

The twelve J=11 negatives are *over-approximation* cases, not claims of
actual reachable counterexamples. One is window 12012012021, i=0,
j=1, v=(-3,7,0). This makes the matching depth test nonvacuous;
the exact full-domain enumerator may not simply return success.

All 65,376 J=12 cases have a labelled common child. The finite census
is independent of the proof of BP2. It guards the claim
`ArBlockUniformWindowCensus`; the infinite implication uses §§1–3, not
merely the finite numerical observation.

## 5. Infinite lift

Every actual positive overlap lies in V and its preceding 12-step
window lies in the enumerator. The necessary cone filter cannot
remove that overlap, and the checked witness is a common entire
child of the two parent tiles. Full starting-coordinate equality
implies geometric equality for any lower length row; original
occurrence membership puts the common child inside the parent
intersection. This proves the main uniform matching assertion.

The conditional block-mass result in the transfer note now applies
with C=3, R=7/3, L=2 and J=12. In physical level-0 units, a common
child occupies at least 1/(R 2^12) of its parent overlap, and
the safe contraction delta is 1/(2 R 2^12)=3/57344. Iterate disjoint
12-step blocks, then use persistence of full matches under the
remaining inflation steps. All lengths are positive integers.
The displayed mismatch bound follows for all N. At N<12 it gives
the harmless bound one.

## 6. Uniform finite balanced-pair graph and productivity

There is an additional all-depth consequence for this block family.
Use the finite forward automaton that reads 0, then either 1 followed
by 2 or 2 followed by 1, always returning to the initial block boundary.
At every automaton state place all ordered swap roots (ab,ba).
Read it backwards: on a reverse edge labelled alpha_i, inflate both
words by alpha_i and factor into the actual irreducible balanced blocks
(the red operation). Retain the lower automaton state with each child.
Every finite such reverse path extends to an actual infinite directive
concatenation: its lower state is reachable from the initial state,
its upper state has an infinite continuation, and the path itself
supplies the intervening forward labels in reverse order. Thus this
reverse graph is a complete source presentation for the family, not
an assumed arbitrary collection of context-free edges.

**Uniform word bound.** Every reachable balanced block has each word
of length at most 19,114.

To prove it, consider the complete swap images at depth k from upper
level N. If N-k<12, their entire lengths in letters are at most
2*2^11=4096. Otherwise partition the equal physical intervals at depth
k+12 into their positive overlap cells. In level-0 length units each
cell has length at most max ell^(k+12), which is at most

    2^12 max ell^k <= (7/3) 2^12 min ell^k.

Every such cell contains a common labelled child at depth k by the
uniform certificate. Its start and end are equal full prefix-Parikh
cuts in the depth-k words. Hence every point of the interval is within
H=(7/3) 2^12 min ell^k of a balanced cut (choose a cell containing the
point in its closure). At the midpoint of two consecutive cuts, each
cut is at least half their separation away; therefore the separation
is at most 2H. Every letter at depth k has length >= min ell^k,
so the symbolic length of every intervening irreducible balanced
block is <= floor(2*(7/3)*2^12)=19114.

The actual iterated red blocks are exactly the balanced factors of the
complete swap images: a parent equal-Parikh boundary persists under
every substitution and reduction within the parent introduces precisely
the remaining cuts. Induction gives the identification at every depth.
Thus every reverse graph state has the bound. With finite alphabet,
finite automaton and bounded word lengths, its full reachable carrier
is finite. No literal graph of this size has to be enumerated to prove
its finiteness.

**Uniform productivity.** Take a reachable balanced block and any legal
reverse extension of length 12 at its automaton state. Realize the combined
path in an actual infinite directive as above. The nonempty balanced block
has equal full-Parikh endpoints and occupies the same physical subinterval
on both tracks. It contains a positive overlap of the covering parents.
The matching theorem gives a common child within that interval, with
equal label and equal full prefix-Parikh start after 12 steps.
The child end also agrees, so their singleton pair is a coincidence
factor in the actual red decomposition of the inflated block.
Every legal 12-step reverse directive extension therefore permits a
coincidence *descendant* of every reachable state. This is existential
child selection for each directive extension, not a claim that every
individual child path reaches coincidence.

The statements close the finite-carrier and uniform-productivity
targets for this particular skew-product presentation. They do not settle
T2 for arbitrary directive shifts or identify this graph with BST19
geometric coincidence.

## 7. Verification, novelty and boundary

Canonical: `kernel/sadic/ar_block_coincidence.mojo` and
`kernel/tests/test_ar_block_coincidence.mojo`. Independent oracle:
`reference/sadic_reference/ar_block_coincidence.py` and
`tests/test_ar_block_coincidence.py`. The existing vector battery
and its comparison driver include every finite window and ratio/domain
counts. Supported J=11,12 only; invalid windows are refused. Prefix
coordinates are at most 4096, keys fit comfortably in machine Int, and
matrix-vector arithmetic and tally sums use checked operations.

The independent local oracle found the totals in §4 with original
ordinal sums 8,923,230 (each track, J=11) and 21,669,860 (each track,
J=12). Hosted fresh native replay and receipt-based coverage are the
acceptance boundary; do not describe local Python as Mojo or Lean.

The source gate is BST19 Proposition 9.3, the existing T1 and uniform
block-mass argument. BST19 Theorem 3.8 already supplies PDS for its
recurrent bounded-weak-partial-quotient AR class. The contribution here
is the explicit **uniform literal coincidence-depth** certificate
with an exponential full-tag mismatch bound on the entire stated block
family, including arbitrary binary block orders. No priority claim
relative to all AR coincidence literature is made pending a dedicated
novelty audit.

Remaining research: derive window coverage and matching for broader
directive presentations, including the cases without uniform balance or
length ratio. The geometric-coincidence consumer at BST19's actual
hypotheses remains separate, as does the all-depth T2 graph finiteness
question outside the block family, autonomous phase-family and Laurent annihilator lifts, and
G7 Lean formalization. Neither general S-adic closure nor a Lyapunov
sign follows.

Initial hosted replay at head `67533321a3e1e4e6a91de37ee97dfc1afcf8d91b`,
[run 48861473979](https://github.com/larsbx/s-adic-pisot-conjecture-research/actions/runs/48861473979),
job 150253245187, refused the module before the new finite test executed:
`Ratio` requires explicit value transfer at assignment and return.
The replacement head uses ownership transfers only at those two sites
and adds the written finite-BPA consequence, leaving the finite domain
and child-witness arithmetic unchanged. Fresh-hosted receipts are
required for the replacement head.
