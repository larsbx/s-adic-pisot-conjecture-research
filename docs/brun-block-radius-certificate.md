# Three-letter left-Brun block radius and window certificate

**Status:** repository-proved discrete literal-ancestor contraction for a fixed block and a certified window language. No analytic or spectral implication, no claim about general Brun directives, and no novelty assertion. Base: merged #27 (5bd4ad57ed8826a7c01ae56242bcfdc8b5cbf424); #28's regeneration approach is retained independently, without importing its AR generator.

The convention is beta_ij(j)=ij, every other letter fixed (periodic.py and periodic.mojo). A legal successor is the same pair or starts with the previous pair's second letter. The left-Brun block B=(beta_01 beta_12 beta_20)^4 has image lengths 129,60,88. Its incidence rows are (60,28,41), (41,19,28), (28,13,19). The literal ancestor is M_B x minus the Parikh column of a selected prefix. The opposite literal order does not share its prefix discrepancy certificate.

## Unbounded radius

Let R(x)=max |x_i|. For any positive integer lower row and half-open slab face, the output has a nonpositive and a nonnegative coordinate; the stronger support predicate is mixed signs or nonnegative with zero labelled coordinate. Every one of 277 literal prefix occurrences is regenerated. The three signed row differences (28,-41,0), (13,0,-28), (0,28,-41) have residual L1 norms 6,5,6 and exact maximum prefix discrepancies 54,30,54. Consequently comparison of opposite-sign coordinates proves 13 R(y) <= 5 R(x)+30. Every K>=4 gives a strict integer drop. This part uses no finite carrier enumeration.

## Kernel certification of small radius

The affine estimate gives output radius <=3 for input <=3. Every prefix count lies in [0,60] x [0,41] x [0,28]. Consequently a possible input must have M_B x in [-3,63] x [-3,44] x [-3,31]. The complete filtered list of 54 input triples is rebuilt in Lean, and equality with nine six-triple chunks is kernel-proved. Each chunk checks every literal occurrence with the smallest positive input radius max(1,R(x)), using an independently verified incremental prefix-count table. No caller-supplied omissions are accepted. The chunk conclusions are composed to prove the original three full-cube Boolean equalities, as well as the unbounded strict radius theorem. The chunk layout avoids monolithic reduction resource exhaustion.

The canonical Mojo certificate regenerates all words via the existing left-Brun shift, and its signed-support filter is deliberately not the ratio-cone AR filter. The forward Python oracle uses independent literal composition/slicing. Exact receipts for K=1,2,3 are (18,0), (53,0), (115,1), counting supported occurrences and maximal output radius. Controls include rank-increase 4->8, exact row and boundary checks, missing prefix mutation, and shorter-cycle expansion.

## Window contraction

Combining the strict drop for 1<=K<=5 with the affine bound for K>=6 gives 5 R(y)<=4 R(x) on B. Zero is absorbing by nonpositive prefix displacement plus valid slab support. For one elementary Brun step, the only prefix correction on the receiving coordinate is 0 or 1, and all other coordinates are unchanged; radius is <=3 R(x), including zero. Lean binds this normalized formula to actual literal incidence and prefixes. Both inequalities apply to actual labelled ancestors on half-open positive lower slabs.

A window of five B copies and one elementary step (at any of six positions), with the entire directive word admissible, has

    3125 R(next) <= 3072 R(input).

This is a strict integer drop for nonzero input. The literal window trace theorem composes actual block and elementary ancestor relations; the repeated-window radius capture theorem gives zero after at most K windows from radius K. Among the 36 placements and gap labels for the fixed orientation, 14 yield admissible finite words; 22 are rejected. The concrete window B^5 beta_01 is admissible across its own repeat seam. This supplies a nonempty admissible language with controlled expansion; it is not a theorem for arbitrary gaps, arbitrary block recurrence, arbitrary phase of a directive, other orientations, or higher dimensions. In particular no uniform projected cocycle or Pisot condition is deduced.

## Reproduction

The CI Lean audit builds the base and nine chunk modules in separate compiler invocations then the final literal window theorem. The cross-language battery adds four exact facts (three small radii and the window census). Run Python and Mojo regression suites and the pinned Lean/axiom audit as in AGENTS.md. No existing evidence or checks are removed.
