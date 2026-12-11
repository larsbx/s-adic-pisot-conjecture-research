# General S-adic coincidence: variable windows, certificates and the uniform-depth obstruction

**Status:** exact conditional general transfer and a negative result about
uniform depth, with a new Lean proof plane. The Lean acceptance boundary is
the pinned compiler and transitive-axiom audit. The general S-adic Pisot
conjecture remains open. Neither geometric coincidence nor convergence of
the weighted products is inferred from balance or recurrence alone.

Source baseline: merged PR #21, main
`3588eb1c0055fdd3d90bbaf6010018613f535582`, with the complete
AR 012/021 finite-window proof. This work generalizes its mechanism,
not its particular 12-step witness table.

## 1. Why a universal fixed block depth is false

For the binary right Arnoux–Rauzy substitutions

    alpha_0: 0 -> 0, 1 -> 10
    alpha_1: 0 -> 01, 1 -> 1,

take a directive obtained by concatenating, for n=1,2,..., all binary
words of length n in lexicographic order. Every finite word, in
particular every initial directive prefix, occurs in arbitrarily late
blocks. Both labels occur infinitely often, as do arbitrarily long
constant zero runs. Hence the directive is recurrent and primitive.
The matrices are nonnegative unimodular; products containing both
letters are positive. For every tail, all sufficiently long products
are consequently positive integral 2-by-2 matrices of determinant 1
and trace t>=3. Their polynomial x^2-tx+1 is irreducible over Q:
the integer discriminant t^2-4 lies strictly between (t-1)^2 and t^2
for t>=3. This gives algebraic irreducibility in the BST19 sense.

**Literature gate, verified.** Berthé–Delecroix, *Beyond substitutive
dynamical systems: S-adic expansions*, RIMS Kôkyûroku Bessatsu B46
(2014), [Example 3.2, pp. 14–15, and §6.4, p. 34](https://www.irif.fr/~berthe/Articles/SurveyRIMS-Last.pdf),
identifies the languages of the right-sturmian morphisms above with
Sturmian languages when the directive is not ultimately constant,
and records 1-balance. Both assumptions hold for every tail of our
sequence. Thus it has even uniformly 1-balanced tail languages and
falls within the unimodular, recurrent, primitive, algebraically
irreducible balanced class of
[BST19 Conjecture 3.5](https://www.numdam.org/article/AIF_2019__69_3_1347_0.pdf).
This does not assert that the S-adic conjecture fails.

For any prescribed J>=1, choose an upper level N ending in J copies of
alpha_0. Use the swap seed (01,10) at N. Its first parent tiles have
labels 0 and 1, both starting at zero, and positive overlap. Inflation
over these J steps gives their literal child words

    alpha_0^J(0) = 0,
    alpha_0^J(1) = 1 0^J.

No child of the first word coincides with a child of the second; the
only top label 0 starts at zero, whereas every bottom label 0 starts
after a positive-length label 1. Equivalently, the top full Parikh
tag is ((0,0),0); the bottom tags of label 0 have second coordinate
one. No common full tag exists. The same obstruction holds at
every smaller depth in the run. Thus this *single* directive has
no uniform J bounding the matching depth of every positive swap
overlap. The two-letter example is itself a classical pure discrete
system; the claimed obstruction is to fixed raw directive depth, not
to spectrum.

The length ratios also grow without bound: alpha_0^J takes the old
length row (x,y) to (x,y+Jx), so max/min is at least J. This is why
neither the uniform ratio assumption nor the fixed-window premise
may be dropped. Invoking stationary BP2 for isolated products would
not prevent such a run.

## 1a. A positive theorem for arbitrary binary right-AR directives

The failure of a uniform local depth does not even prevent uniform
absolute swap-defect control. For every finite (possibly constant)
directive word w over 0,1, there is a common suffix T_w with

    Phi_w(01) = 01 T_w,      Phi_w(10) = 10 T_w,
    |T_w| >= |w|.

Indeed each elementary right-AR map alpha_i takes those two words to
01 i alpha_i(T_w) and 10 i alpha_i(T_w). Nonerasure gives the length
bound by induction in the repository's outer-composition order.
The first two letters of the two tracks have distinct full-position
tags, but after those letters the prefix Parikh counts are identical
and the suffix tags coincide. Thus the directed full-tag mismatch
count equals exactly 2 for every finite word, and its normalized
value is at most 2/(|w|+2). No recurrence, balance, or bounded gaps
are needed for this exact word theorem.

This also bounds the literal swap-seed BPA graph in the full binary
right-AR shift: every reduction has its one noncoincident swap block
and singleton equal-letter blocks thereafter; swapping track order
does not change the statement. A noncoincident block has a coincident
descendant after every single directive step, even though individual
positive overlap parents can require arbitrarily long depth.
This distinction between balanced-block productivity and overlap-cell
productivity is essential.

The Lean endpoints `binary_common_tail`, `binary_defect_two` and
`binary_directive_defect` check the actual arbitrary finite word
identities, the exact full-tag mismatch count, and the length bound.
This is a genuine nonstationary affirmative case independent of the
stationary Best–Peres theorem and of the abstract mass premise.
It is not a new spectral theorem for general binary morphisms.

## 2. General finite window domains

Let A have d>=2 letters, fixed for now. For a nonerasing directive
write Phi_[k,N) for the literal composite in descending inflation order.
For each upper depth k with C_k-balanced tail language, Lemma S of T1
bounds every equal-index swap difference Delta by C_k in each coordinate
and sum Delta=0. The total positive and negative masses are equal and
at most

    H_k = floor(d/2) C_k,

because the smaller of the positive and negative supports has at most
floor(d/2) entries. Let ell^k be the positive row of level-0 image
lengths, R_k=max ell/min ell. If top index p and bottom index q have
a positive overlap, the start offset is
v=pi(V[:q])-pi(U[:p]). As in PR #21,

    |ell Delta(p)| <= H_k (ell_max-ell_min),
    |q-p| < R_k + H_k (R_k-1) = F_k.

Use Q_k=ceil(F_k)-1, the greatest integer strictly less than F_k.
Then |sum v|<=Q_k. When sum v>=0 the negative mass of v is at most
H_k; when sum v<=0 its positive mass is at most H_k. In either
case all coordinates lie in [-Q_k-H_k,Q_k+H_k]. This provides a
finite offset domain for ANY dimension and ANY finite C_k,R_k
bounds. No uniformity across depths is required for a single upper
window. Use the coarser T1 bounds if desired; C_k is an input from
an actual infinite-language proof, never inferred by a finite sample.

For a lower block B=Phi_[t,k), z=M_B v, actual positive lower row u,
actual overlap requires u(z+M_B e_j)>0 and u(M_B e_i-z)>0.
The necessary coordinate filter of PR #21 remains valid in every
dimension and for nonnegative (not necessarily positive) M_B:
retain only when each displayed coefficient vector has a positive
coordinate. This is a sound over-approximation; sufficiency is not
needed or asserted outside the positive case. Check actual occurrences
r,s in B(i), B(j) by exact full offset

    B(i)[r] = B(j)[s],
    M_B v + pi(B(j)[:s]) = pi(B(i)[:r]).

A witness is a common whole lower tile inside the parent intersection.
Thus any complete certificate on the finite candidate domain supplies
matching for every required actual occurrence in that particular
window. Any failed over-approximation case is inconclusive for actual
reachability until its source is established. For a finite directive
presentation the union over a bounded set of windows and uniform C,R
is finite; the general S-adic hypotheses do not supply those bounds.

## 3. Variable-block mass product: general conditional theorem

Fix a finite upper seed N and a descent to depth zero by contiguous
blocks, with arbitrary block lengths. Good cells have the same label
and full start, hence their descendants remain good. At each selected
block t<k assume every required positive unmatched parent overlap
has a full-offset labelled common child in the actual lower words.
Let W be the maximum image length of B, and let R=a/b>=1 bound the
length ratio at the lower depth t, with positive integers a,b.

For a bad parent of physical length m, one witnessed common child
has length w>=min ell^t. The upper parent tile occupies at most
max ell^k<=W max ell^t. It follows that b*m<=a*W*w.
Let (d_i,n_i)=(2 a W, 2 a W-b) for that block. Its remaining bad
length m' satisfies m'+w<=m, so

    d_i m' <= n_i m.

This last inequality is exact integer arithmetic and is proved in
Lean. Sum over disjoint parent cells; matched cells are persistent.
For a block not certified, use (d_i,n_i)=(1,1) and persistence alone.
Let B_0 be the total initial bad length, B_end the final bad length.
The schedule theorem gives, for every finite descent,

    (product_i d_i) B_end <= (product_i n_i) B_0.

The products need not be bounded by a fixed power. In level-0 units
B_end is the full-tag mismatch count D_N. The total initial interval
length equals |Phi_[0,N)(ab)|, which bounds B_0. This is a general exact
finite quantitative transfer under explicit local occurrence
certificates, including nonuniform gaps and strengths.

For example, if for every epsilon=p/q>0 and all sufficiently large
N the schedule guarantees q*product_i n_i <= p*product_i d_i
(with positive denominators), normalized mismatch tends to zero.
A sufficient special case is an unbounded count of disjoint certified
windows of uniformly positive matching strength in every long prefix.
These are extra global obligations. No convergence is inferred just
because infinitely many windows are certified: unboundedly weak
fractions can retain a positive product.

With a uniform common block length J, uniform R and image cap L,
this specializes to the previous factor 1-1/(2 R L^J). On the
012/021 AR family R=7/3 and J=12 gives the exact
keep/den ratio 57341/57344, now checked by the Lean uniform schedule
endpoint conditional on the literal mass comparisons.

## 4. Conditional finite uniform graph (general presentation)

Suppose a finite directive automaton has complete source-path
realization and uniform length ratio R and one-step image cap L.
Assume that for every lower level k and each upper seed N>=k+H
there is a certified matching block [t,u) inside [k,k+H),
with u>t>=k, whose witness condition covers every positive swap
overlap at u for that seed. Then every irreducible balanced block at
depth k has word length at most floor(2 R L^H) (including the
short N-k<H case).

Indeed the u-overlap cells have physical lengths bounded by
L^H max ell^k. Their matched children at t give full equal-Parikh
cuts, which persist to k. Every point is within R L^H min ell^k
of such a cut; consecutive balanced cuts have separation at most
twice that distance. Divide by min ell^k. The iterated exact red
operation is precisely the factorization at these cuts because
balanced boundaries persist under nonerasing morphisms. Reachable
words in the source-realized finite automaton therefore form a finite
skew-product carrier. If each legal reverse extension of H steps
includes a certified block on the required reachable source interval,
it also has a labelled coincidence descendant. This is the
conditional generalization of PR #21, not an unconditional T2 result.

## 5. Lean source and verification boundary

The core-only Lean v4.24.0 module
[`proof/SAdicUniform.lean`](../proof/SAdicUniform.lean)
checks the following finite mathematical subresults:

- `cell_retention`, `partition_retention`, `valid_of_length`:
  local witness mass, summed parent-cell comparisons and the
  safe numerator/denominator representation.
- `schedule_retention`, `uniform_retention`, `ar_retention`:
  variable products, constant powers and the exact PR #21 ratio.
- `parikh_append`, `dot_add`, `witness_aligned`:
  actual list occurrences with full integer Parikh starts imply
  equality under the finite integer length functional.
- `constant_run_no_match`: for every natural run length, the literal
  binary child words have disjoint full-tag sets.

The CI job scans proof sources for admitted or compiler-trusting
steps, compiles at the pinned toolchain, and requires each transitive
axiom receipt to be a subset of the ordinary Lean foundations.
The binary right-AR full-tag defect theorem is also a direct word-level endpoint, not an assumption of matching.
The written source-level bridge still uses the actual cell partition,
tail-balance theorem and occurrence-coverage construction. The
general offset bound, graph/geometry binding and Sturmian language
import are written mathematics; they are not yet end-to-end Lean
theorems. The PR #21 finite census remains canonical Mojo plus
independent exact oracle, not 65,376 kernel-checked Lean witnesses.
A full formalization must bind these representations and certify
coverage in Lean rather than assume the mass premises.

Remaining general obligations: derive actual variable-window
matching from the relevant S-adic hypotheses, control the cumulative
weighted product, extend coverage to nonuniform balance/ratios,
and construct the BST19 geometric coincidence bridge. Unimodularity,
recurrence, balance or negative second Lyapunov exponent alone have
not been shown here to supply these premises. In particular the fixed
J target itself cannot represent the whole conjecture. A variable
schedule and genuine geometric criterion are the appropriate route.

Initial proof replay on head `4d915116b41ce564e82cc050ecd1180dbb2a50a4` (run 48864373990, job 150263534966) checked nine of ten endpoints with ordinary foundational axioms; the constant-run no-match proof stopped at a nonsimplified pair projection. The replacement simplifies that projection and adds the independently derived binary common-tail/defect theorem. Fresh exact-head replay of all endpoints is required.
