# Signed carrier: complete literal quotient and rank-checker correspondence

Initial proposal base: `a7ee84d7d14b6c87878030b64727bbbddf3d7e88`
(merged #26). Reconciled against main
`5bd4ad57ed8826a7c01ae56242bcfdc8b5cbf424` (merged #27).
No claim status changes.

**Role after #27.** The all-dimensional right-AR unbounded-window rank in
[the origin-cover proof](ar-unbounded-window-rank-2026-12-12.md) removes the
need for this finite-carrier route to establish right-AR geometric finiteness.
The work here is an independent concrete finite-domain replay and a
rigorously specified certificate method for further investigations. Its
restricted AR4/AR5 scope neither weakens nor supersedes #27's origin-cover
theorem or its separately conditional spectral implication.

## Result and precise hypotheses

For a dimension-d integer vector with label j, define positive and negative
signed masses P,N, B the smaller-mass budget and R=2B+1. The support predicate
requires the exact dimension, 0 ≤ j < d, min(P,N) ≤ B, P,N ≤ R, N ≤ 2P, and
the strict upper slab filter:

* if the distinguished coordinate is positive, P−1 < 2N;
* otherwise P < 2(N+1).

The formal signed-prefix recursion enumerates this entire support before
quotienting. In particular, a labelled representative is *not* replaced by
an arbitrary single orbit representative before computing its transitions.

For a literal directive word w define its right-AR substitution by ordered
expansion, with the first letter outermost. Each incidence column counts
the actual image word. For an occurrence decomposition
`sigma_w(j) = pre ++ i :: suffix`, the reverse candidate is
`(M_w x − Parikh(pre), i)`. Only candidates in support are included.
The graph is conservative because possible prefixes need not all be
selected by one positive row.

The quotient uses the distinguished coordinate followed by the sorted
multiset of all other coordinates. A supplied injective alphabet map
permuting the finite domain carries the entire literal image, its
selected prefix, the incidence action and the ancestor coordinate
to the corresponding relabeled data. Both support and key are preserved.
The map need only respect the actual finite coordinates; the reindexing
hypothesis in the theorem is restricted to those coordinates.

This gives a proof that every supported literal edge occurs in the graph
for the relabeled order. Specializing that order to the standard order
uses a relabeling sending a complete permutation block to the standard
one. The theorem takes the relabeling and the reindexed input vector as
explicit arguments; a general constructor for them from a permutation
list remains a separate obligation.

## Checker

`checkCarrier` consumes an untrusted partial rank table on those keys.
It constructs the support and all edges itself, so omitting a representative
or edge from a producer's graph cannot suppress a check. Every enumerated
vertex and edge endpoint must have a rank strictly below K. An edge out of
zero must return to zero; a strict-to-strict edge must decrease rank.
Extra entries in a rank table do not affect the theorem.

The Lean theorem `checked_capture` applies the existing
`bounded_rank_capture` result to an actual sequence of quotient keys.
Its hypotheses include a successful checker, an initial supported face
and membership of each step in the generated edge relation.
There is no analytic orbit-to-face promotion.

## Replay and verification boundary

`SAdicQuotientReplay.lean` is a non-authoritative executable proof-plane
control. It computes the rank table by bounded longest-path relaxation,
checks the previously established raw state, orbit and raw edge counts,
compares erosion cardinalities with the canonical receipts, and invokes
the checker on the generated table. Missing ranks and strict self-loops
are separately rejected. These computations, if successful, are executable
evidence, not a kernel proof of the Boolean equality for the large graph.

The existing Mojo and Python implementations are unchanged and remain
the canonical kernel and independent oracle. No rank is inferred from
matching counts alone, and the formal correctness theorem does not assume
the existing counts.

The intended finite domains are AR4 (B=4, K=6) and AR5 (B=8, K=9).
The AR4 executable proof-plane replay passed locally:
`(16976, 869, 7362, [868,553,537,489,354,69,0])`.
The source compiles for AR5, but the AR5 full proof-plane replay has
not yet been run. Its existing canonical receipts are unchanged.
The proposed pinned CI replays AR4 and audits all 143 endpoints (115 from main plus 28 new).
AR5 resource scaling and concrete replay remain next obligations.

## Remaining obligations for this finite-certificate route

* Finish concrete checker receipts and bind them to the kernel theorem
  without relying on native computation as a foundational axiom.
* Construct the finite permutation normalization and reindexed face
  from the domain hypotheses; connect the actual half-open selected
  heights and geometric support to the formal edge.
* Extend the finite-certificate approach to other directive families only
  with their own sound support and transition hypotheses. The analytic
  return-tail balance and spectrum obligations in #27 remain separate.
* Preserve the restricted recurrent complete permutation-block AR4/AR5
  scope of *these certificates*. Do not alter the broader right-AR
  origin-cover theorem or conditional spectral claim established in #27.
