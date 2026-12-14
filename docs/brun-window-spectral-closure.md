# Pure discrete spectrum for recurrent certified three-letter Brun windows

**Status:** written theorem with exact finite certificates and a Lean integer
proof plane (not an end-to-end formalization of the analytic spectral theorem).
This closes the **recurrent certified-window class** of #29, not arbitrary
Brun directives, arbitrary gaps, or the higher-dimensional Pisot condition.
No claim of literature novelty. Base: merged #29, commit
155599f63330d862a20da79d4412be2423244ebf. All of #29's scope is retained.

## Theorem

Use the literal left-Brun convention beta_ij(j)=ij, beta_ij(k)=k for k!=j,
i!=j, with the ordered directive composition of #29. Let
B=(beta_01 beta_12 beta_20)^4. Suppose the entire infinite elementary
directive is an admissible concatenation of 61-step windows, each formed by
five copies of B and one elementary Brun substitution in any of the six
positions (with legal seams between windows). Assume the elementary directive
is recurrent: every initial finite prefix occurs at an arbitrarily late
position. Then the associated S-adic shift has pure discrete symbolic spectrum
and admits the measurable toral conjugacy and natural coding of BST19
Theorem 3.1. Recurrence is a hypothesis, not a consequence of window coverage.
The periodic example of #29 is one case; arbitrary concatenations of
B^5 beta_01 and B^5 beta_20 have legal seams, so recurrent nonperiodic bit
sequences (e.g. Thue--Morse) give nonstationary examples. The two windows
are distinct fixed-length words; periodicity of the elementary encoding would
imply periodicity of the bits (shift by 61 times the period).

## 1. Exact projected signed mass (not the integer radius)

For a normalized positive frequency f at a tail, let
pi_f(v)=v-f*sum(v). On the sum-zero hyperplane put
m(v)=sum_i max(0,v_i)=(1/2)*sum_i |v_i|. This is a norm there.
Every zero-sum vector is a nonnegative combination of swaps e_i-e_j with
coefficient sum m(v): use v_i^+ v_j^-/m(v) for positive i, negative j.
The zero vector is trivial. The triangle inequality therefore reduces the
induced operator norm to the finite swap domain.

Coherent positive frequencies exist: the nested closed normalized prefix
cones are nonempty compact sets with nonempty intersection. Pick one
frequency in the intersection; unimodularity determines its normalized
inverse images at all tails, which are nonnegative. Eventual positive
products from every tail make each of these vectors strictly positive.
For M from t to k and coherent frequencies,
M f_k is parallel to f_t, so pi_t M v = pi_t M pi_k v. Thus the induced
operators compose on the common sum-zero hyperplane.

The three literal columns c of B are (60,41,28), (28,19,13), (41,28,19),
having sums 129,60,88. At the upper frequency f_t, the normalized direction
of M_B f_{t+12} lies in the convex hull of its normalized columns.
For fixed v the projection is affine in f_t and m is convex on its image.
It suffices to check, at every normalized column c/sum(c), the exact
integer numerator

    m(sum(c)*v - sum(v)*c).

For an operator input swap, v is the difference of two actual columns of B;
for a literal proper prefix digit, v is its Parikh column. The exact finite
domain consists of 27 column/signed-swap cases (including equal columns,
both orientations) and 831 column/prefix cases (277 actual occurrences
across three columns). Maximum ratios are 1/5 and 1 respectively:
 
    ||T_B||_m <= 1/5,      digit bound D_B <= 1.

The bound 1/5 is attained for the vertex c=(28,19,13) and
v=(32,22,15), so one cannot replace it by 1/6 in this domain.
The independent Python oracle composes literal words forward and counts
proper prefixes by slices. Canonical Mojo uses the actual shift and its
composite/matrix infrastructure. Lean regenerates the same literal columns,
checks all directed swaps, and checks the digit bound at each column,
with prefix membership routed through the existing complete literal table.
The convexity and swap argument above is written real mathematics, not
inferred from the literal ancestor-radius theorem.

For an arbitrary elementary Brun step E, its incidence columns are
nonnegative and of lengths 1,1,2. For any normalized positive f,
m(pi_f(e_i))<=1, since positive mass of e_i-f is 1-f_i. The projected
image of a swap therefore has mass at most the sum of two column lengths,
at most 3 for distinct columns; identical columns give zero. This elementary
estimate has no admissibility requirement. Proper prefix digits are either
empty or a single letter and have projected mass <=1. These two bounds
also apply to partial windows. The common B block bound requires coherent
frequencies but no frequency sampling.

## 2. Window contraction and uniform tail balance

The product over each complete window, irrespective of gap placement,
has projected operator norm bounded by

    q = 3*(1/5)^5 = 3/3125 < 1.

Any literal proper prefix of a window decomposes into an ordered sum of
at most six proper-prefix digits from its component substitutions,
transported by preceding incidence products. Coherence lets us apply
the projected operator to each digit. Each digit has mass <=1, and any
preceding product has norm <=3 (at most one gap, all other components B).
The window digit bound is therefore D<=18. This is a conservative
bound, not a claim of optimality. It applies even without materializing
exponentially long window images.

Let A=3^60 and S=sum_{h=0}^{59}3^h < A. For any elementary tail t and
any finite interval [t,k), split it into an initial fragment of at most
60 elementary steps, whole windows, and a final fragment of at most
60 elementary steps. When no full boundary occurs, use just one fragment;
the same estimates apply. Every fragment has operator bound <= A and
proper prefix digit bound <= S. Iterating the literal ordered prefix
decomposition over these pieces, and summing projected mass, bounds a
proper prefix by

    S + A*(D/(1-q) + S) < A^2 + 20*A,

since 18/(1-3/3125) < 19. The image of a single letter at the end, i.e.
a full prefix, is also covered: its projected mass is <= A^2 by operator
composition and m(pi(e_j))<=1. Empty prefixes have mass zero.

Every factor of any finite composite image is the difference of two
prefixes; every difference of two equal-length factors is the difference
of four prefixes. Its scalar sum is zero, hence pi is the identity on
that difference. On sum-zero vectors every absolute coordinate is
bounded by m. Thus all tail languages are C-balanced, with the explicit
integer constant

    C = 4*(A^2 + 20*A),     A = 3^60.

This very coarse bound suffices because the geometry certificate has
unbounded input radius. It is uniform in elementary tails and not just
sampled depths or selected block boundaries.

## 3. Primitivity and eventual algebraic irreducibility

Each elementary incidence matrix is an integral transvection, determinant 1.
Any product containing a complete B is positive: B is positive and all
elementary factors have nonnegative entries and diagonal at least one.
Every tail has a B within finitely many steps. This supplies primitivity.

For a fixed start t, consider any sufficiently long finite product
P=M_[t,k). It is positive and unimodular. Choose its positive Perron
eigenvector f, normalized to total 1. At the two ends choose the same
f; at intermediate depths use normalized suffix images of f.
These are coherent positive directions (no assumption is made about
admissibility across the hypothetical periodic seam). The same exact
operator estimates apply, so on the quotient by span(f) the end-to-end
linear map is conjugate, using pi_f, to a map on the sum-zero plane
of norm at most

    A^2 q^m,

where m is the number of complete certified windows in [t,k).
For each fixed t, m tends to infinity as k increases. In fact the exact
integer inequality 3^139 < 3125^19 (kernel-checked) implies the bound is
<1 as soon as there are 19 complete windows, since A^2=3^120. The dominant root is >1 by
positivity and integral row sums; the other two eigenvalues, including
complex ones if present, have modulus <1 by the induced norm bound
on the real quotient (spectral radius of a real linear operator is
bounded by any real induced norm). Thus P is Pisot in the matrix sense.
If its monic integral characteristic polynomial factored over Q,
Gauss's lemma would give a nonconstant monic integral factor omitting
the simple Perron root. Its roots all have modulus <1, and unimodularity
makes its constant coefficient nonzero. The absolute value of that
integer coefficient would be <1, a contradiction. This supplies eventual
algebraic irreducibility at every fixed tail, not just the spectral
property of individual B matrices.

## 4. Strong coincidence and all-late-depth geometric finiteness

Every image of B has common first letter 0 (checked against the actual
literal composition in Lean). Thus any finite prefix at a tail containing
B has a common first letter in all its images: any preceding nonerasing
prefix preserves the common initial word and any subsequent nonerasing
suffix selects a first B-image. This is positive strong coincidence with
empty prefixes. The direction is essential: it is not the negative
coincidence of right-AR.

For any base prefix ending at elementary depth n and any integer labelled
upper slab face with radius <=K, descend through the actual selected
literal occurrences. The length rows are positive integer rows
1^T M_[0,k); splitting the image into its literal ordered children
partitions its half-open interval, selecting exactly one child. The
ancestor coordinate is M y minus the literal prefix Parikh column, so
actual lower slab membership follows by subtracting the selected left
endpoint, as in #27 and #29. For the trailing incomplete window of
at most 60 steps, the elementary **radius** theorem of #29 bounds
its output radius by A*K (the projected norm q is not used here).
Every full reverse window then decreases any nonzero integer radius,
and zero stays zero (half-open containment at height zero selects
the empty prefix). At least A*K full reverse windows suffice to reach
coordinate zero; the finite-trace capture endpoint in the new Lean file
does not require an infinite extension of that finite descent. Subsequent
steps preserve zero. In particular every depth n>=61*A*K has at least
A*K complete windows, and every upper slab face in the radius-K cube
belongs to the dual origin union E*_1(sigma_[0,n)) of all base origin
faces. Incidence products are integral invertible, so the ancestor equation
is exactly the inverse-incidence definition of the dual face.
Every fixed Euclidean ball lies in an integer cube, so this is the
geometric-finiteness hypothesis at every sufficiently late elementary
depth in BST19 Proposition 7.10, not merely along window boundaries.

## 5. Spectral closure and trust boundary

Source rechecked: Berthé--Steiner--Thuswaldner, Ann. Inst. Fourier 69
(2019), [published article](https://www.numdam.org/article/AIF_2019__69_3_1347_0.pdf),
Theorem 3.1, Definition 5.8, Lemma 5.9 and Proposition 7.10.
These inputs are already identified in the repository literature gate.
The recurring elementary-prefix assumption and all-tail uniform balance
supply exactly the uniform return-tail balance of Theorem 3.1. Together
with primitive unimodular incidence and eventual algebraic irreducibility,
Lemma 5.9 supplies PRICE. Positive strong coincidence and all-late-depth
origin-union coverage now give tiling via Proposition 7.10. Theorem 3.1
yields the measurable toral conjugacy and pure discrete symbolic spectrum.
No measure-generic assumption or Lyapunov exponent is substituted for these
deterministic hypotheses.

The projected-column finite arithmetic and finite literal capture are
kernel checked; the coherent frequency construction, convexity with real
coefficients, uniform balance, Perron factor argument, identification of
integer origin cover with the analytic geometry, and imported spectral
theorems remain written mathematics. The theorem is repository-proved
using those gated imports; it is not a Lean formalization of spectral
analysis. For arbitrary directives outside the certified window language
the required bounds and/or balance may fail; in particular the d=5..10
Pisot condition stays open. No unrestricted S-adic PSC closure is asserted.
