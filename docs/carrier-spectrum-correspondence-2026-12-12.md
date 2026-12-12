# Carrier-to-spectrum correspondence: proposed proof-plane increment

Base: main `01ea5420be119cefcf89a28b8f2ff2a5d5bfe0aa` (PR #25).
PR #24's 59 audited endpoints and all certificate algorithms are retained.
PR #25 separates mass and dual receipt scopes; do not recombine their local
statistics. In particular the older dual balance receipt is
`27/40,193/208,96,784`, not the signed-carrier receipt.

## Native correspondence

The new `SAdicCarrier.lean` proves both directions of literal occurrence
enumeration, including repetitions. A selected literal split and its actual
ancestor coordinate induce an edge provided the endpoint is in support.
The interval and monotone-prefix budget lemmas justify the pruning rules
of the existing signed-coordinate generator. They do not yet prove that
the Python/Mojo generators enumerate the entire mathematical domain.

For scaled natural masses with a common fixed denominator, the existing
four- and five-dimensional affine bounds yield strict decrease above the
respective absorbing budgets. Combined with the two previously audited
mass invariants, the generic absorption theorem gives a finite entry bound.
A real coherent frequency need not have a common rational denominator:
the real-valued burn-in remains the geometric-series argument in PR #24,
not an application of this discrete theorem.

The new segment theorem consumes the existing strict-path relation,
and the capture theorem combines its empty erosion criterion with zero
absorption. It requires actual edge coverage across the segment, and
emptiness in the same relation, not just a reported number of surviving
vertices. A separate rank consumer allows an alternative exact certificate
in which every strict edge decreases a natural rank below the horizon.
Neither consumer silently interprets a graph count as a proposition.

The word-level common-final theorem establishes the negative coincidence
witness for an elementary right-AR substitution applied to any nonempty
word. The outermost substitution of any nonempty complete block gives
the same final letter for every image; the matching suffixes are empty.
Independent tests check all 24 and 120 full permutation composites.

## Source gate and spectral ladder

The following particular published statements were re-read for this
proposal. They are verified literature inputs, not declarations added to
the Lean kernel.

* Berthé–Steiner–Thuswaldner, *Geometry, dynamics, and arithmetic of
  S-adic shifts*, AIF 69 (2019), pp. 1347–1409,
  https://www.numdam.org/article/AIF_2019__69_3_1347_0.pdf :
  Definition 5.8 and Lemma 5.9 (p. 1378): primitivity, algebraic
  irreducibility and prefix returns with one uniform balance constant
  at the end of each return imply PRICE. The uniform-tail bounds from
  PR #24 suffice if the recurrent block directive is given. Recurrence
  is an explicit input, not a consequence of permutations.
* BST19 Remark 7.8 (pp. 1392–1393): negative strong coincidence requires
  a common selected letter in suffixes with equal trailing Parikh vectors
  at one common prefix depth. The word-level common-final theorem gives
  this using two empty trailing suffixes. It is not positive coincidence.
* BST19 Proposition 7.10 and Remark 7.11 (pp. 1394–1395): for unimodular
  directives with PRICE, negative strong coincidence and arbitrarily
  large balls in the union of origin-face descendants at every sufficiently
  large depth suffice for tiling. This uses the union over origin labels,
  not an assertion that all those faces share one ancestor label.
* BST19 Theorem 3.1: under its stated assumptions, tiling gives the
  measurable toral conjugacy and pure discrete spectrum. This is a
  literature implication; the analytic objects are not Lean definitions
  in the present proof plane.
* Avila–Delecroix, *Some monoids of Pisot matrices*,
  https://arxiv.org/pdf/1506.03692, Theorem 1: a product of fully
  subtractive matrices is primitive exactly when every index appears;
  primitive products have the Pisot property. Right-AR column incidence
  is the transpose convention; transposing a product reverses the word.
  For these full blocks, every nonempty product includes every index.
  Unimodularity rules out zero roots; a proper monic integer factor
  omitting the dominant root would have nonzero constant term of
  absolute value below one. This supplies the written irreducibility
  argument, not an independently checked Lean algebraic theorem.

The existing written chain is therefore maintained:
complete blocks + recurrence + uniform balance + irreducibility
→ PRICE; literal final letter → negative coincidence;
complete support + literal edge coverage + burn-in + empty strict erosion
→ geometric finiteness; then BST19 → tiling → spectrum.

## Remaining load-bearing obligations

1. Formalize the generator recursion and complete representative
   enumeration, not merely its pruning inequalities.
2. Bind actual matrix action, ordered prefix Parikh columns and selected
   half-open occurrence to the quotient edge; prove orbit equality under
   arbitrary alphabet permutations at both endpoints.
3. Produce a checkable edge/rank certificate or exact empty erosion
   receipt for the same quotient relation (869 and 26805 orbits;
   horizons 6 and 9). Missing vertices or edges must fail closed;
   matching counts alone do not settle identity or support completeness.
4. Formalize the coherent real projection, convex cone bounds and
   uniform-tail balance, or pin independently verified formal equivalents.
   Complete the actual BST face/ball identification.
5. Bind the spectral literature implications to concrete formal
   definitions if end-to-end kernel verification is required.

Scope does not extend to dimensions ≥6, repeated-label windows outside
complete permutation blocks, nonrecurrent directives, arbitrary unimodular
substitutions, or BST19 Conjecture 3.5. No claim status changes.
