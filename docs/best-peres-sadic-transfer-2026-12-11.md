# Best–Peres transfer: from periodic points to a nonstationary certificate

**Status:** conditional theorems and open research targets. The stationary
inputs are conditional on BP1/BP2 at the [source gate](literature-gate-2026-12-11-best-peres.md).
The block-certificate argument below is elementary and independent of those
inputs. No general S-adic theorem or formal Lean acceptance is asserted.

## 1. The immediate periodic-point reduction

Assume BP1. Under the hypotheses of BST23 Theorem 3.1 other than the spectral
property of the periodic point, the existence of a periodic Pisot point of
positive range suffices for the theorem's a.e. bounded natural coding and pure
discrete spectrum conclusions.

Indeed the faithful realization at a point of period p is a repetition of
the realized p-letter directive block. Its composite has the incidence
product of that point. By BST23 Definition 2.3 this characteristic polynomial
is the minimal polynomial of a Pisot number, and by Remark 3.2 the associated
system is substitutive. Apply BP1 to the composite and, if needed, take the
one-sided factor of the two-sided shift. All *other* hypotheses of BST23
Theorem 3.1 are unchanged.

Consequences for the existing programme:

- Brun d = 5,...,10: the already available periodic witnesses remain usable;
  the measure-theoretic Pisot condition remains the obstruction in C′.
- Jacobi–Perron d = 4,...,10: seek actual admissible periodic Pisot points,
  positive range, and verify positive algorithm, nonsingularity, faithful
  realization and the measure Pisot condition. A separate BPA termination
  certificate would no longer be necessary for the spectral premise.
- Selmer 4 and known Brun/Arnoux–Rauzy a.e. cases: retain the original
  independent evidence and established conclusions.
- Reverse and other nonunimodular algorithms: BP1 covers their stationary
  irreducible Pisot composites but does not extend BST19 or BST23 beyond
  their stated hypotheses. Gate the transfer separately.
- Every-sequence BST19 conjecture: no closure follows from an a.e. theorem.

## 2. The common finite algebra

Let A be a finite alphabet, with column-convention incidence M_phi and
Parikh column pi(w). Let E(w) be the finite edge chain
```
E(w) = sum_{r < |w|} X^{pi(w[:r])} e_{w[r]}
```
over the group ring of the integer lattice. Its norm is the sum of the
absolute coefficients. The exact action of a nonerasing substitution phi is
```
P_phi(X^v e_i) = X^{M_phi v} E(phi(i)).
P_(phi o psi) = P_phi o P_psi.
P_phi(X^v c) = X^{M_phi v} P_phi(c).
```
These identities result by concatenating each literal child image, including
repeated occurrences; no eigenvalue, balance or legality assumption is used.
They apply to every finite directive product
`Phi_[k,N) = sigma_k o ... o sigma_(N-1)` in the repository convention.
Inflation follows the directive **from N down to k**, not in temporal index
order.

Let D(u,v) count the tiles in u whose full tag (prefix Parikh column, label)
is absent in v, for balanced words u and v. Every word has increasing
prefix-total degree, so no tag repeats; the words have equal length. Hence
`2D(u,v) = ||E(u)-E(v)||_1`. Full Parikh equality must not be replaced by
equality under an integral length row, which can identify distinct columns.

Adjacent transpositions connect any two words with the same Parikh vector.
For words that differ in just one adjacent transposition, their edge-chain
difference is a translate of the elementary square, because the preceding
prefix is unchanged and the remainder starts at the same lattice point.
Telescoping along t such transpositions yields
```
||P_Phi(E(u)-E(v))||_1
  <= t * max_{a != b} ||P_Phi(E(ab)-E(ba))||_1.
```
This transfers a swap estimate to each fixed balanced seed; it is not a
bound uniform in arbitrary seed length. Also
`||P_phi(c)||_1 <= L_phi ||c||_1`, where
`L_phi = max_i |phi(i)|`, by the triangle inequality. Both are finite,
exact identities/inequalities, not numerical spectrum estimates.

### Stationary anchor and eventually periodic prefixes (conditional on BP2)

For a primitive irreducible Pisot composite tau with expansion lambda,
BP2 bounds each lattice square at power m by C lambda^((1-epsilon)m).
The preceding adjacent-swap inequality extends this to any fixed balanced
seed, with a seed-dependent constant. Because the entries of the Perron
length vector are rationally independent, equality of positioned starts in
BP2 is equivalent to the full prefix-tag equality used above.

For a fixed leading directive block pi0 followed by repetitions of a fixed
period w, write a prefix composite as
`pi0 o tau^m o rho_r` with rho_r one of finitely many partial-period
composites. The pair (rho_r(ab),rho_r(ba)) is balanced. The triangle bound
through pi0 therefore gives an upper bound C' lambda^((1-epsilon)m)
on the level-0 chain norm, uniformly in the partial phase r and seed
letters. The positive Perron lengths imply |tau^m(z)| is bounded below by
a positive constant times lambda^m for each nonempty seed z; nonerasure
preserves a lower bound under pi0. Thus the normalized full-tag mismatch
proportion tends exponentially to zero for eventually periodic directives
with a PIP repeating composite, including finite initial and terminal phases.
This is an exact combinatorial estimate, not a statement of PDS for an
arbitrary morphic image.

In the stationary case a positive-width seed overlap with no coincident
descendant would retain its whole initial interval as normalized mismatch at
every inflation depth, contradicting BP2. Thus all reachable positive
overlaps of every swap seed are productive. Combine with the parent's
[all-seed overlap-depth result](https://github.com/larsbx/pisot-substitution-conjecture-research/blob/24ff9f83aaca0f163a50e3f2dbad264e741d058f/docs/bpa-termination-by-overlap-depth-2026-10-02.md)
on its stated scope, or the already gated BST23 Proposition 6.1 on unimodular
composites. This is the bridge to BH, A1′ and G1 at periodic points, not an
unconditional import or a nonstationary completeness claim.

## 3. Uniform block mismatch decay (conditional certificate)

The following finite certificate criterion targets the G4/T2 frontier.
Let sigma be a nonerasing directive on A, and assume global bounds
```
ell^k_i = |Phi_[0,k)(i)|,
1 <= ell^k_i <= R ell^k_j  for every k,i,j,
L = sup_{k,i} |sigma_k(i)| < infinity.
```
Use the literal overlap types (i,j,v) of T1, where v is *bottom start minus
top start*, in Parikh coordinates. Suppose there is an integer J >= 1 such
that the following condition holds for **every** N, every swap seed at N,
and every positive-interior overlap of its inflated pair at each depth
k >= J:

For the actual lower block B = Phi_[k-J,k), there are original occurrence
indices r,s in B(i), B(j) satisfying
```
B(i)[r] = B(j)[s],
M_B v + pi(B(j)[:s]) - pi(B(i)[:r]) = 0.
```

This is a labelled, full-offset-zero witness in the *actual* composite. It
must be checked for all required occurrences (or a sound over-approximation),
not just a chosen path or a periodic composite. For each ordered window
record the original child indices; competing windows need not have the
same witness.

**Conclusion.** Put W = L^J and delta = 1/(2RW). For every N and distinct a,b,
the level-0 mismatch satisfies
```
D(Phi_[0,N)(ab), Phi_[0,N)(ba)) / |Phi_[0,N)(ab)|
    <= (1-delta)^floor(N/J).
```

**Proof.** At depth k partition the common physical interval of the two
words by all their tile endpoints, using the level-0 lengths ell^k.
Its cells are positive overlaps of the fixed top and bottom tile
occurrences. Inflation by B to depth k-J preserves physical length, because
ell^k = ell^(k-J) M_B, and the partition refines. Mark a cell good when its
covering tiles have the same label and full Parikh starting coordinate.
A good cell and all its subdivisions remain matched: the same occurrence
in the two identical images has exactly the same new Parikh coordinate.

A bad cell has length at most max_i ell^k_i. The certified occurrence equality
gives a common whole child tile contained in the intersection of the two
parents and hence within this cell. Its physical length is at least
min_i ell^(k-J)_i. Since each image B(i) has at most W letters,
```
max_i ell^k_i <= W max_i ell^(k-J)_i <= WR min_i ell^(k-J)_i.
```
At least 1/(WR) of each bad cell is therefore good after the block.
Using the smaller delta above avoids a degenerate factor of zero.
Summing over cells and iterating disjoint J-blocks from N towards zero
gives the normalized bound; the remaining fewer than J levels cannot
destroy a full match. At level zero every letter has length one, and
unmatched full-tag cells count D exactly. Endpoints have zero mass and
are not counted. This proves the inequality.

No lower bound on the widths of *all* nonstationary overlap cells is
needed: the whole coincident child supplies the lower bound. In particular,
a pool of integer offsets, without the matching witnesses, is insufficient.

### Finite presentation and what to check

With T1's uniform balance and length ratio, use its bound on v and record the
actual ordered J-block in the directive presentation. The resulting possible
types and windows are finite for a finite substitution alphabet. A certificate
must cover every actual seed-reachable overlap/window combination. One may
certify a larger finite set, but failed witnesses on spurious cases are not
counterexamples. The algebraic equality above can be decided by integer
arithmetic alone; exact labels and original indices are required. A finite
pool without transition/source coverage is not a certificate; a cap is
inconclusive.

This criterion is sufficient for uniform level-0 full-tag decay, not a claim
that T1, T1′, the bounded-anchor condition, balance, or negative second
Lyapunov exponent furnish the matching witnesses. At a single stationary
point BP2 gives existence of a bound on productive depth for the finite
Perron-overlap graph; transporting that bound to arbitrary S-adic windows
requires the source/length conventions to match. A common exponent for
several unrelated stationary composites does not prove the block condition.

## 4. G4 transfer ledger and unresolved obligations

| Parent result or object | Disposition in S-adic |
|---|---|
| BP1 classical stationary spectrum | Conditional at periodic composites; leaves positive range, faithfulness and algorithm Pisot input intact |
| BP2 lattice-cycle action | Exact finite cocycle identity transfers; quantitative bound only at stationary and eventually periodic anchors unless a new uniform estimate is supplied |
| PSC all-seed overlap productivity/BH/A1′/G1 | Conditional periodic consequence of BP2 with exact overlap binding; nonstationary source coverage and transition presentation left open |
| Finite overlap pool (T1, T1′, W) | Reuse as currently scoped; no automatic finite complete skew-product graph |
| BP maximal equal-phase families | Nonstationary analogue needs a compact hierarchy/directive natural extension and a fibrewise maximality argument compatible with varying levels |
| BP Laurent annihilator span | Need a nonstationary phase/frequency and cycle-span proof; cannot replace one stationary invariant matrix by a product without controlling the phase fibres |
| BP denominator removal | Need uniform separation of translated support heights relative to word scales; variable length rows can annihilate distinct lattice vectors. T1 alone supplies no such estimate |
| BST19 geometric coincidence | Need to convert new decay or certified coincidences to the exact geometric-coincidence hypothesis, with all PRICE and balance assumptions retained |
| Brun / Jacobi–Perron Lyapunov question | Independent; a positive periodic Pisot witness does not determine measure-a.e. theta_2 |

## 5. Next research unit

1. Build the exact source/window presentation for T1/W, beginning with the
   existing nonperiodic Thue–Morse-directed Arnoux–Rauzy 012/021 fixture.
   Verify actual admissible windows and complete occurrence coverage.
2. Determine whether a bounded J and matching witnesses exist, using the
   canonical Mojo kernel and independent Python oracle; test first and
   reuse the shared finite-math-kernels primitives. If the exhaustive
   over-approximation fails, identify spurious states versus true reachable
   negatives. Do not promote bounded checks.
3. Formally prove the finite chain-action, transposition and block-mass
   inequalities in the proof plane; then bind actual indexed witnesses
   and finite-state coverage. Maintain a separate BST19 geometric transfer.
4. In parallel, use the periodic-point reduction for Jacobi–Perron; retain
   exact admissibility/Pisot/positive-range tests and the independent
   measure Pisot-condition obligation.
5. Study nonautonomous maximal families/annihilators as the potential route
   to genuinely every-sequence geometric coincidence, rather than imposing
   a stationary repeated-power assumption on all directives.

Controls: a constant identity directive has a finite type pool but its swap
seed has no matched descendant. Thue–Morse substitution 0->01, 1->10 has
persistent mismatch and reducible singular incidence, so it violates the BP
hypotheses. A positive length row (1,1) identifies the distinct prefixes
(1,0) and (0,1), so physical alignment alone cannot certify the full-vector
equation. The existing non-Pisot Brun periodic controls reject any inference
that every admissible periodic composite is Pisot. These are scope controls,
not counterexamples to the S-adic conjecture.

## 6. Bounded review controls (evidence, not a canonical kernel)

A separate exact-integer review script checked 1,296 pairs of two-letter
nonerasing morphisms (images of length one or two), including composition,
chain-to-word correspondence, and the operator norm bound. It checked the
actual cells and full-offset witnesses at all relevant depths of Fibonacci
prefixes through depth 10 (J=3: 381 cells, zero witness failures), and the
first 12 directive symbols of the Thue–Morse 012/021 Arnoux–Rauzy fixture
(J=5: 2,030 cells across 36 seed/prefix cases, zero witness failures;
J=4: 77 witness failures). The stated rational mass bound held for each
certified case. Identity, Thue–Morse substitution and equal-length distinct
Parikh-tag controls passed. These bounded results motivate G5; they do not
certify infinite coverage, a sharp uniform J, or any new spectral endpoint.
The script was not installed as a canonical implementation or a finite-domain
claim.
