# Complete-permutation AR families: projected mass and finite dual carriers

**Status:** proposed written proof for recurrent permutation-block directives
in dimensions 4 and 5, with complete exact finite-domain certificates
independently replayed in Python and a canonical Mojo acceptance gate.
Core integer correspondence lemmas compile in Lean; the real projection,
coherent cone and imported spectral theorem are written mathematics, not
end-to-end kernel theorems. This does not close BST19 Conjecture 3.5.

Baseline: merged PR #23, main
`a07c4fbecfc4d2a5a17dbf149939a024368956ba`.
Retain its A/B certificate, exact half-open ancestor model and scope.

## 1. Statement and principal reduction

Let `alpha_s(s)=s`, `alpha_s(j)=js` for `j!=s` on d letters.
A permutation block is the actual composite of d elementary maps in any
order containing each elementary label exactly once. There are d! such
block words. For d=4 and d=5, every **recurrent block directive** over
this entire family has geometric finiteness and pure discrete spectrum,
conditional on acceptance of the finite tables below. There is no
restriction on the initial block prefix and no requirement that any
particular finite block word occur. Primitivity and algebraic
irreducibility use complete blocks; recurrence is an explicit input.

The proof uses a stable finite carrier after a finite, radius-dependent
burn-in. Strict (nonzero spatial-coordinate) paths in the carrier
disappear after at most six or nine complete reverse blocks,
respectively. A finite carrier with a cycle would be inconclusive,
because the graph deliberately forgets the precise frequency and row
parameters. The zero-coordinate face may retain any letter label.

## 2. A projected signed-mass norm in any dimension

For coherent frequencies f_n normalized by sum(f_n)=1, put
pi_n(x)=x-f_n sum(x). They exist for primitive right-AR directives
by the nested normalized positive cones argument of the preceding
AR4 note: pick a point in all normalized prefix cones, then take
its normalized inverse images. Future positivity makes each f_n
strictly positive. For a window matrix M from level t to k,
M f_k is parallel to f_t and

    pi_t M = T_[t,k) pi_k,
    T_[t,k) = pi_t M restricted to sum-zero vectors.

On the sum-zero space use

    m(x) = sum_i max(0,x_i) = (1/2) sum_i |x_i|.

Every nonzero x is a positive linear combination of e_i-e_j with
coefficient sum m(x). Explicitly, the coefficients on positive and
negative supports are x_i^+ x_j^- / m(x). Thus a bound at swaps implies
the same induced norm bound. Also |x_i|<=m(x), and m is invariant under
alphabet relabeling.

For an elementary AR matrix M_s and sum-zero x, M_s x agrees with x
except its s-coordinate is replaced by zero, and sum(M_s x)=-x_s.
Hence

    T_s x = x - x_s e_s + x_s f_t.

This is the restriction of a nonnegative column-stochastic operator:
all columns except s are their unit columns and column s is f_t.
Its positive-mass norm on sum-zero vectors is at most one. To see this,
transport the positive and negative parts of x as two distributions;
each retains mass m(x), and cancellation cannot increase it.

Consider a complete reverse window, and a swap e_i-e_j. Before its
first active label i or j, every other elementary operator fixes the
swap. When its first active label is i, the result is f-e_j and
its mass is 1-f_j; with first active j use e_i-f and loss f_i.
Subsequent operators are nonexpanding. If every frequency coordinate
used in that window is >=epsilon>0, the complete window has norm at
most 1-epsilon. This argument is independent of dimension and
does not require a fixed order.

If every sliding H-elementary-step window contains all labels,
each future H-step incidence product is strictly positive integral:
when label s first occurs its column already has its own unit
coordinate, and that row is added to every other column. Entries
remain nondecreasing. Every column length is at most 2^H.
Each f_t is a normalized positive-cone column combination from
that product, so every f_t coordinate is >=2^(-H).
Each H-step block has contraction <=1-2^(-H). Elementary proper
prefixes are empty or one letter, with projected mass <=1.
The projected prefix digits of a complete H-window have mass <=H
by nonexpansion. The prefix expansion series therefore bounds every
finite-image prefix by H*2^H. Full images occur as proper prefixes
of later images, because AR preserves initial letters and complete
windows increase lengths. A factor is the difference of two prefixes;
two factors of equal length give a zero-sum difference of four prefixes.
Thus **4H*2^H is a uniform balance constant at every elementary tail**
for this bounded-gap class, in every dimension.

This is a sufficient derived bound, not an assertion that unbounded
gaps preclude balance or that weak partial quotients alone suffice in
arbitrary dimension. See BST19, §3.2: their three-letter results already
cover bounded weak partial quotients with recurrence, and Proposition
9.4 relates bounded strong partial quotients to linear recurrence.
The all-dimension mass argument is not a novelty claim against the
balance literature.

## 3. Sharper exact permutation-block constants

For a block B with matrix M and the following block with matrix N,
f_t is in the convex hull of normalized columns c of MN, since
it is the normalization of MN f_{k+1}. The projected vector is
v-c*sum(v)/sum(c), where v is either M(e_i-e_j) or the Parikh
column of a literal proper prefix of B(a). Its exact signed-mass
numerator is

    sum_i max(0, sum(c)*v_i - c_i*sum(v)).

By convexity in f_t and the swap decomposition, all such columns
and unordered swaps suffice. Every first permutation block can
be relabeled to 0,1,...,d-1, and the next block then ranges over
all d! permutations. All proper prefixes including the empty
prefix are enumerated, retaining labels and literal order.
No sampled frequencies, spectral numerics or floating arithmetic
enter the certificate.

| d | max operator theta | max prefix D | operator cases | prefix cases | floor(4D/(1-theta)) |
|---|---:|---:|---:|---:|---:|
| 2 | 3/7 | 5/8 | 4 | 20 | 4 |
| 3 | 3/5 | 37/44 | 54 | 306 | 8 |
| 4 | 41/57 | 75/68 | 576 | 4704 | 15 |
| 5 | 119/143 | 1165/904 | 6000 | 77400 | 30 |
| 6 | 2595/2923 | 1051/716 | 64800 | 1386720 | 52 |

The last column bounds every coordinate of every equal-length
factor difference at every block boundary, via the same four-prefix
argument and the geometric series D/(1-theta). Flooring is sound
because coordinate differences are integers. These estimates need
not be optimal. d=6 has a balance certificate but no carrier
exclusion certificate in this work.

## 4. Literal dual ancestry has a finite attracting carrier

Use the exact literal selected-height formula from PR #23. For a
valid upper face [y,j], its ancestor [x,i] in the previous block is

    x=M y-p,  i=B(j)[r],

where p is the actual Parikh prefix of that selected occurrence.
The half-open slabs select the unique occurrence. Therefore the
projected masses along a real reverse descent obey

    m(pi_t(x)) <= theta*m(pi_k(y))+D.

This is a bound on **dual selected-height ancestors**, not an
estimate of the average unmatched primal tags. For an upper cube
of finite radius R about zero, m(pi_k(y))<=dR, since pi_k(e_i)
has mass <=1. After b reverse complete blocks the bound is

    theta^b dR + D*(1-theta^b)/(1-theta).

For d=4, D/(1-theta)=4275/1088<4; for d=5 it is
166595/21696<8. Put B=4 or 8 respectively. For every fixed R
there exists a finite b(R) such that the bound is <=B. The same
bound persists under any further reverse block because theta*B+D<B.
This holds for every actual face and every actual block selection.

At every block boundary the length row w=1^T M_[0,k) satisfies
max(w)/min(w)<=2. For the standard permutation block each row
of its positive incidence matrix has maximal entry at most twice
its minimal entry; this is checked against the literal standard
matrix, and relabeling preserves it. Every positive row times
such a matrix has the same ratio bound. The base row is all ones.

Let the integer face coordinate y have signed masses P=sum y_i^+
and N=sum y_i^-. Write t=sum(y)=P-N, and p=y-t f_k.
If t>=0 then the negative mass of p is at least N; if t<=0
then the positive mass of p is at least P. Hence min(P,N)<=m(p).
Thus in the absorbing projected-mass budget B,

    min(P,N)<=B.

For any positive w with w_min<=w_i<=2*w_min, the slab conditions
w y>=0 and w(y-e_j)<0 require

    N <= 2P,
    P(y-e_j) < 2 N(y-e_j).

The second is genuinely strict. When y_j>0 it says P-1<2N;
otherwise it says P<2(N+1). Consequently P<=2N+1, and so

    P<=2B+1, N<=2B+1.

The exact integer carrier is all (y,j) satisfying these necessary
inequalities. It is independent of an unknown actual frequency.
A coarser alternative in dimension four follows from
|w p|<=m(p)(w_max-w_min) and |t|<=2+m(p), giving
||y||_infty<=2B+2=10. Both domains are tested.

## 5. Complete strict-path exclusion, not sampled convergence

Enumerate all integer vectors in the carrier with all labels j.
For the standard permutation block, compute z=M y, and for **every**
actual literal proper prefix p at position r of B(j), include
an arc to (z-p,B(j)[r]) if its coordinates and label satisfy the
carrier conditions. This includes the true selected child since
its actual positive row satisfies the bound and the burn-in
budget persists. It may include spurious choices with inconsistent
rows, frequencies or window histories. No claim of literal
reachability is made for an arbitrary graph path.

Normalize face orbits by recording the value of the labelled
coordinate, followed by the sorted values of all other coordinates.
An alphabet relabeling of any permutation block to the standard
block conjugates literal words, Parikh columns, incidence action
and label; thus every actual edge appears in the quotient. All
representatives are enumerated, not just one representative per
source orbit. The quotient may add more spurious paths.

Every zero-coordinate face maps to another zero-coordinate face:
its height is zero, so the selected child is first, with empty
prefix. In the overapproximation any nonempty p would give
z-p=-p and fail the lower slab filter. The zero orbit is absorbing.

Let S_0 be all nonzero orbits and use the exact decreasing sequence

    S_(r+1) = { u in S_r : exists v in S_r with (u,v) an arc }.

A path with r strict edges and all vertices nonzero implies
its initial vertex lies in S_r (by path truncation and induction).
Thus S_r empty excludes every true strict path of that length.
For the coarse cube and the two tighter signed-mass domains
the independently computed complete counts are:

| Domain | raw labelled states | orbits incl. zero | raw arcs |
|---|---:|---:|---:|
| d4 radius-10 | 330384 | 15202 | 166332 |
| d4 signed mass B=4 | 16976 | 869 | 7362 |
| d5 signed mass B=8 | 2429225 | 26805 | 892409 |

| strict edges r | d4 radius-10 | d4 signed | d5 signed |
|---|---:|---:|---:|
| 0 | 15201 | 868 | 26804 |
| 1 | 10461 | 553 | 14528 |
| 2 | 10247 | 537 | 14356 |
| 3 | 10195 | 489 | 14324 |
| 4 | 10026 | 354 | 14240 |
| 5 | 9041 | 69 | 13900 |
| 6 | 4753 | 0 | 12004 |
| 7 | 173 | 0 | 5111 |
| 8 | 0 | 0 | 362 |
| 9 | 0 | 0 | 0 |

Raw arcs include duplicates after quotienting. They are counted
consistently by the native and reference procedures; Python uses
sets for the erosion. Controls include the strict right slab
boundary, nonpositive-height candidates, a persistent strict
self-loop, an escaping zero and an out-of-domain endpoint.
The signed coordinate generator prunes only if a partial signed
mass already violates a final bound (both masses are monotone
under coordinate extension).

For every fixed R and n sufficiently large that n>=b(R)+6
(d=4) or b(R)+9 (d=5), all upper faces in the origin cube
first enter the absorbing budget, then reach spatial coordinate
zero, then remain zero to base level. This proves the geometric
finiteness property in the sense of BST19 §2.11 for the block
directive: the union of dual descendants of all base faces
[0,i] contains every radius-R ball about zero at all sufficiently
large block depths. It does not require a single common ancestor
label in that origin ball. That distinction is load-bearing.

## 6. Literature transfer and precise boundary

Rechecked BST19, [published article](https://www.numdam.org/article/AIF_2019__69_3_1347_0.pdf),
Theorem 3.1 (pp. 1361–1362), Proposition 7.10 (p. 1394),
Remark 7.11 (p. 1395), Lemma 5.9 and §2.11. Under PRICE,
Proposition 7.10 requires geometric finiteness together with
strong coincidence (the union of base-origin descendants is
sufficient for the geometric part). Remark 7.11 explicitly
allows the negative strong coincidence version. Right AR
maps have a common final letter, so every permutation block
composite has a common final letter, satisfying negative
strong coincidence by empty matching suffixes (not a primal
mismatch inference).

All elementary matrices are unimodular. Complete blocks are
positive. Avila–Delecroix, [Some monoids of Pisot matrices,
Theorem 1](https://arxiv.org/pdf/1506.03692), applies to
transposed products containing every label; order reverses
under transposition but completeness persists. All nonempty
permutation-block products are primitive Pisot. Their
characteristic polynomials are irreducible over Q by the
integer-mononic factor argument in the AR4 note: a proper
factor not containing the dominant root would have nonzero
integer constant term of modulus <1. Thus algebraic
irreducibility holds at all block tails. Recurrence is assumed,
and the mass cone yields uniform tail balance. Theorem 3.1
and Lemma 5.9 give PRICE under these hypotheses. Proposition
7.10 and Remark 7.11 now supply tiling, and Theorem 3.1 gives
the spectral and toral-coding conclusions. This proof does
not use the prior A/B prefix table or probability-generic
directive claims.

The prior mixed-cylinder approach can still serve as a
regression: the nine blocks

    0123 3210 2013 1302 0123 3210 2013 1302 0123

with C=15, length row (5054733861,4726675072,3994731404,2715124078),
center (88,-302,-119,537), radius 44 and target [0,1] have
1815738 labelled faces and zero failures in complete direct
Python replay. This is redundant to the stronger all-prefix
carrier proof but tests actual selected heights separately.

## 7. Proof kernel boundary and next obligations

Lean file SAdicMass checks scaled redistribution and cancellation,
overlap persistence, generic literal relabeling, signed slab
necessity, signed-budget extraction, the two rational mass
invariants, and strict-path erosion soundness. The native graph
and cone enumerations are finite certificates; neither their
full enumeration nor the real geometry/leverage imported
above is run inside the Lean kernel.

The next obligation is **not** another finite catalogue of
prefix words. It is a continuation-preserving graph or
ranking for arbitrary complete (possibly repeated-letter)
windows, and for dimensions >=6. Then replace the uniform
bounded-gap estimates with variable-return certificates at
PRICE returns. The present signed-mass contract depends on
column-stochastic elementary AR operators; for arbitrary
unimodular substitutions no such positive-mass contraction
is yet derived. General closure requires a replacement norm
or exact source-bound selected-height exclusion valid without
these special assumptions. Falling outside a finite carrier
or encountering a conservative graph cycle remains
inconclusive, never a counterexample to the conjecture.
