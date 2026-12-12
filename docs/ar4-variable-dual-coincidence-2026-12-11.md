# Variable-window dual coincidence and a four-letter recurrent family

**Status:** complete written finite-to-geometric proof with exact finite
arithmetic certificates; source acceptance requires native/oracle and Lean
checks. It closes BST19 geometric coincidence for the stated nonstationary
family, not for arbitrary S-adic directives. The cited spectral theorem
and the positive-frequency geometry are not re-proved in Lean.

## 1. Main higher-dimensional result

Use the right Arnoux–Rauzy morphisms alpha_i(i)=i, alpha_i(j)=ji (j!=i)
on four letters. Define the two actual composite substitutions

    A = alpha_0 alpha_1 alpha_2 alpha_3,
    B = alpha_0 alpha_1 alpha_3 alpha_2.

For every **recurrent** infinite sequence of the two substitutions A,B
the associated S-adic shift has
pure discrete spectrum and its Rauzy subtiles form the tiling in
BST19 Theorem 3.1. The block sequence may be nonperiodic (for example
start with A^8 and then concatenate every finite binary block word
of each successive length). Treat A and B as directive symbols,
not as a stationary composite or as merely interchangeable time
groupings of the same word.

The two inputs are an exact uniform tail balance bound C=12 for all
A/B orders, and the complete eight-block prefix catalogue in §8. The original A^8
certificate is retained as a regression.
This proof uses the geometric condition itself, not an inference
from low mismatches in swap words.

## 2. The general dual variable-window bridge

Use column-convention incidence, with ell^k = 1^T M_[0,k).
For an actual upper face [y,j] in the discrete hyperplane
Gamma(ell^k), membership means

    y in Z^d,  0 <= ell^k y < ell^k_j.

See BST19, [§2.10, equation (2.3)](https://www.numdam.org/article/AIF_2019__69_3_1347_0.pdf).
Use any finite window B=Phi_[t,k), M=M_B and u=ell^t, so ell^k=uM.
Its literal image B(j) is nonerasing, with positive lower lengths.
There is a unique original child position r with proper prefix p
and child label i for which

    u pi(p) <= ell^k y < u(pi(p)+e_i).

The actual lower face is

    [x,i] = [M y - pi(p), i].

Its height is ell^k y - u pi(p), in [0,u_i). When M is unimodular
the equation y = M^(-1)(x+pi(p)) is exactly the dual substitution
definition. Thus the inverse of dual inflation on the whole discrete
hyperplane is **deterministic**, with the half-open convention resolving
boundary ties. The source-bound literal prefix and coordinate formulas
above prove both directions; there is no nearest-face approximation.
BST19 Lemma 5.1 gives the same partition property.

For a partition of [0,n) into arbitrary contiguous variable windows,
compose these actual ancestor maps from the top downward. Their
composite is independent of the partition: expanding a selected
parent prefix gives the prefix of the composite word through
concatenation, and its Parikh column is M_lower pi(p) plus the
selected lower prefix. All faces coalescing to one ancestor remain
coalesced under subsequent windows. This is a dual version of
variable-window coincidence, in every dimension and with no fixed J.

At base level ell^0=1 every ancestor [x,i] has sum(x)=0. If a whole
integer cube of upper faces coalesces to one [x,i], unimodularity
permits its common translation by -M_[0,n)^(-1)x; this is an integral
translation in the upper hyperplane (ell^n M^(-1)x = sum x = 0).
After translating the cube and its center in this way, all faces
belong to E_1^*(Phi_[0,n))[0,i]. Our pinned positive certificate
already has x=0, so no translation is needed.

This is deliberately different from the primal mass-product theorem:
an existential common child somewhere in the intersection of two
parents need not be the child **selected by a specified target
height**; a small fraction of unmatched primal tags does not imply
that every face of an upper ball has the same ancestor. The new dual
coverage test supplies precisely this missing obligation, whenever
it succeeds.

## 3. Exact reduction of a projected ball to a finite cube

BST19 Proposition 7.9(4) (source checked, pp. 1393–1394) is sufficient
under PRICE: at some level n with C-balanced tail, find i and z
such that every face [y,j] in Gamma(w) with

    ||pi_{M_[0,n)^(-1)u,1}(y-z)||_infty <= C

belongs to E_1^*(Phi_[0,n))[0,i]. Here w=ell^n and u is a generalized
positive right eigenvector; the norm is the paper's sup norm.
The paper's condition is *a complete projected ball*, so the
certificate must cover all such lattice faces, not just sampled
points. Proposition 7.9 implies tiling and Theorem 3.1(5)–(8)
then gives the spectral and coding conclusions.

We remove the unknown eigenvector from the finite check.
Choose an integer center y0 with 0<=w y0<max(w), and let m be a
maximum-length coordinate. Put

    z = y0 - (w y0 / w_m) e_m,
    R = max(w)/min(w),  H = floor(d/2) C.

Then w z=0 and ||z-y0||_infty<1. Normalize the positive projection
direction f to sum 1. For a projected-ball point write
v=y-z=p+t f, where sum p=0 and ||p||_infty<=C.
The signed masses of p are each at most H, therefore

    |w p| <= H (max(w)-min(w)).
    |t| |w f| = |w v-w p|
              <= max(w)+H(max(w)-min(w)).

We used the true face slab at y, the fact that w z=0, and
w f>=min(w). Thus

    ||v||_infty <= C + R + H(R-1) = K.
    ||y-y0||_infty < K+1.

It suffices to capture every labelled face in the ordinary integer
cube of radius ceil(K)+1 about y0. This is a dimension-independent
**finite sufficient bridge to BST19 7.9(4)**. It works at one
certified variable-window prefix, with its actual tail balance
bound, and does not require a uniform bound on the lengths of all
other directive blocks. Failed larger-cube searches are inconclusive:
the projected ball is smaller and other centers may work.

The general finite algorithm is exact and complete for its declared
cube. Enumerate the d-1 coordinates other than m within their
integer ranges; for each j compute the remaining coordinate
interval from 0<=w y<w_j, intersect with the cube. Since w_m>=w_j,
the interval contains at most one integer. For each surviving face
descend using the literal ancestor map of §2. All labels and
half-open endpoints are retained. Caps or machine overflow refuse
the certificate. This enumeration has no floating eigenvector or
sampling; rounding up K only enlarges the required domain.

The actual primal-to-dual correspondence is now explicit: to use
a primal variable-window certificate as a geometric certificate,
it must bind those deterministic selected-height ancestors for
**every face of the target cube**. This is a new finite checkable
criterion, not the claim that any swap-mismatch estimate alone
implies geometric coincidence.

## 4. Exact tail balance of every four-letter A/B block sequence

Let M_A,M_B be the literal column-incidence matrices. Both are
positive integral unimodular matrices. For any infinite block
sequence choose a coherent sequence of positive normalized
vectors f_n (sum f_n=1) with f_n proportional to M_n f_(n+1).
Existence follows by intersection of the nested compact
normalized positive cones of the prefix products: start with a
vector in their intersection and invert the finite prefix
products. Each inverse lies in the nonnegative cone by the
intersection property and is positive by the next positive
product. In particular f_n is a convex combination of the
normalized columns of M_n M_(n+1).

For zero-sum x put T_n x = (I - f_n 1^T) M_n x. Projection
intertwines the block cocycle:

    pi_{f_n,1} M_n = T_n pi_{f_(n+1),1},

where the operator on the right acts on the zero-sum space, since
M_n f_(n+1) is parallel to f_n. The unit sup-norm ball of this
space in dimension four has six vertices: the permutations of
(1,1,-1,-1). To see this, at a vertex at most one coordinate
could be strictly between -1 and 1; if three coordinates are
endpoints their sum is odd, and the zero-sum fourth must also be
an endpoint. A nontrivial line segment exists if two coordinates
are interior, so there are no other vertices.

The norm of T_n x is convex separately in f_n and x. It suffices
to enumerate the two consecutive block types, four normalized
columns and six zero-sum vertices. There are 96 comparisons.
For a column c with s=sum c and a vector v=M_n x, the exact
sup-norm numerator is max_i |s v_i - c_i sum v|, with denominator
s. The complete finite computation gives

    ||T_n|| <= theta = 27/40.

For the same four block pairs and columns, inspect all actual
proper prefixes p of the individual images in the first block.
The same projected-norm test with v=pi(p) uses 784 comparisons and
gives digit bound D=193/208. The native code enumerates both
finite domains; no matrix spectrum or floating approximation is
involved.

A proper prefix of any finite composite image is a sum of
iterated images of such proper prefix digits, by recursively
locating the original letter containing its endpoint. The
projected norm is at most

    D (1+theta+theta^2+...) = D/(1-theta) = 965/338.

The same bound applies to the full image: it occurs at the
beginning of the next deeper image of that letter and is then
a proper prefix (each full block preserves the initial letter
and has all four letters in its image). Thus every pair of
factor prefixes is bounded. A factor has discrepancy at most
twice this bound, as a difference of prefixes of a common
finite image. For two factors of equal length, their Parikh
difference equals their projected difference (sum zero); hence
it has sup norm at most 4D/(1-theta)=1930/169<12.
This proves **C=12 tail balance uniformly at every block
boundary** for arbitrary A/B orders, including all nonperiodic
orders. It does not extrapolate a balance constant from a finite
language sample.

## 5. The exact four-dimensional capture

Take the initial prefix A^8 (32 elementary AR symbols). The
actual length row and integer center are

    w = (1439975216,1335666256,1134604271,747044834)
    y0 = (267,-361,657,-867)
    w y0 = 44999225.

Hence y0 is a valid center, m=0 is a largest coordinate, and
R=5255384/2726441. With C=12, H=24, the exact bound K is
98667308/2726441, so the required cube radius is 38.
The center on the real hyperplane has first coordinate
384428383447/1439975216 and its remaining coordinates equal
those of y0.

The complete cube contains 1,172,674 labelled upper faces.
The independently written exact reference enumerator directly
locates the child prefix of the *whole composite* at index w y,
using hierarchical prefix Parikh columns, and computes
M y-pi(p). The canonical Mojo computation instead descends the
actual elementary face map at each step. For right AR alpha_s,
the matrix replaces coordinate s by the coordinate sum; the
second literal child is selected precisely when j!=s and the
height reaches the lower length of j. Subtract e_j and the
corresponding height in that case. This realizes §2 without
materializing billion-letter words. Every face descends to the
same base ancestor [0,1]; zero failures in the independent
full-cube exact oracle and a separate complete stepwise Python
check. The label 1 is a zero-based letter index.

The independent negative control at center zero with radius zero
has four faces and only one ancestor [0,1]; three fail.
Nonfaces at a negative height or the right slab boundary and
capped cubes are refused. All accepted source occurrences are
exactly labelled and the two cross-language certificate values
are wired into the existing test/vector gates.

## 6. Geometric conclusion, including genuinely varying directives

For the family in §1, unimodularity holds by the elementary
AR matrices. Each complete block is positive, giving primitivity.
Avila–Delecroix, [*Some monoids of Pisot matrices*, Theorem 1](https://arxiv.org/pdf/1506.03692),
applies to products containing all labels in any dimension
(their fully subtractive matrices are our transposes, reversing
product order). Hence every nonempty product of A/B has simple
Perron root and all other roots strictly inside the unit disk.
Because its determinant is one it has irreducible characteristic
polynomial: a proper monic integer factor without the Perron
root would have nonzero constant coefficient of modulus below
one, impossible. This proves algebraic irreducibility.

Recurrence of the block directive and the uniform C=12 balance at
every block boundary imply the complete assumptions of BST19
Theorem 3.1 and, by its Lemma 5.9, PRICE. Use level n=8 of that
block directive (the same actual matrix/words as the 32
elementary steps). Its tail is C-balanced by §4. The complete
cube certificate selected from §8 and the rational projection enclosure
of §3 then give precisely BST19 Proposition 7.9(4); consequently
the collection C_1 is a tiling, the geometric coincidence
condition holds, and Theorem 3.1(6) supplies pure discrete
spectrum and the stated toral coding. The proof applies even
when the rest of the directive contains both distinct blocks
in recurrent, nonperiodic order. There is no assumption of a
stationary repeating composite.

This is a scoped higher-dimensional geometric closure, independent
of Best–Peres. It relies on the exact finite cube certificate
and published BST19/Avila–Delecroix results, not a new general
spectral theorem or an a.e. result applied to every sequence.
Full priority/novelty review remains separate.

Remaining: extend selected-height coverage beyond the two-block family;
translate primal swap mismatch to the necessary
selected-height coverage, or use an independent dual attack;
extend uniform balance cone certificates and complete dual
coverage beyond this two-block family. The general every-sequence
S-adic Pisot conjecture remains open.

## 7. Formalization boundary

The new `proof/SAdicDual.lean` checks half-open literal child
existence/unique ordinal, deterministic locator correctness, the
ancestor height interval and the cross-multiplied radius bound.
The finite cone and million-face certifier are exact Mojo with
independent Python, not Lean kernel enumerations. The coherent
frequency cone, geometric projection inequalities and application
of BST19/Avila–Delecroix are written mathematics and source-gated
imports. The Lean axiom audit does not credit an end-to-end
formal spectral theorem.

## 8. Removal of the initial A^8 restriction

The catalogue `tests/data/ar4-prefix8-candidates.txt` has one witness
for each of the 128 eight-block words starting with A. Candidate
generation uses exact elementary descent (with deterministic exploratory
sampling to reject unsuitable centers early); candidate acceptance
requires complete enumeration, not that sampling. The separate
direct-composite C++ replay verifies every catalogue entry and its
labelled count, using bounded 128-bit integer arithmetic. The canonical
Mojo regression `kernel/tests/test_ar4_prefix8.mojo` is the acceptance
gate for this extension, alongside the original independent Python
oracle and cross-language test cases. No claim promotion is warranted
until the new canonical regression passes.

The transposition of letters 2 and 3 sends A to B and B to A.
It commutes with right AR literal images and permutes the rows and
columns of the incidence matrix, the weighted height pairing, the slab
labels, and the cube coordinates. The minimum and maximum lengths
and hence the sufficient radius are invariant. A captured cube maps
to the captured cube with permuted center and target label. Thus
each certified A-starting word covers its B-starting complement.
The complete catalogue covers all 256 prefixes of eight blocks.

For any recurrent A/B directive, apply the balance argument in §4
to the tail at level 8 and select the catalogue certificate for its
actual eight-block prefix (relabel if necessary). The remaining
hypotheses and application of the source-gated spectral result are
exactly those in §6. This gives the written implication for every
recurrent A/B directive, conditional on acceptance of the finite
catalogue. It is not a general S-adic Pisot proof and not a Lean
formalization of the spectral imported theorem.

The weighted-window Python oracle also checks a complete small cube
for partitions of the mixed elementary word 01230132 into one,
two, three and eight windows. At each cut it uses the actual lower
length row, not a unit row. Nonpartitions are rejected. Lean checks
the nested selected-height interval, additive coordinate identity,
literal concatenation locator, elementary image relabeling, block
exchange, dot/slab/cube invariance, literal elementary dual-step
equivariance, length-row equivariance, and composed descent under
relabeling and window concatenation. These
are component correspondence lemmas; the source-bound native
implementation and full spectral implication remain outside Lean.
