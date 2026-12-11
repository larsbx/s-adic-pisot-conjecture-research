# G0 gate: Best–Peres and the stationary-to-S-adic transfer

**Status:** source audit and conditional transfer decision. Best–Peres is a
serious proposed resolution of the stationary conjecture; independent replay
and review are outstanding. This gate does not mark the S-adic conjecture or
any new external result as accepted.

## Source pins

- Andrew Best and Yuval Peres, *The Pisot substitution conjecture via edit
  exponents*, [Hexagon 2612.00557v1](https://hexagonmath.org/2612.00557v1),
  2026-12-06, Theorems 1–2, Sections 2–7.
- [Lean source](https://github.com/slakov/pisot/tree/84f475a9b5fa8d0163fb2604c584fbd2ad70ce65),
  exact commit `84f475a9b5fa8d0163fb2604c584fbd2ad70ce65`;
  Lean 4.24.0, Mathlib lock `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.
  [Hosted run 47060162044](https://github.com/slakov/pisot/actions/runs/47060162044),
  job 144093370071, exact head and successful source scan, build, theorem
  types and transitive axiom check. This is hosted verification, not a fresh
  independent local kernel run.
- Barge–Štimac–Williams, [DCDS 33 (2013), 579–597](https://doi.org/10.3934/dcds.2013.33.579),
  Theorem 3.1; [published text](https://www.aimsciences.org/data/article/export-pdf?id=dd44671f-baa1-43e5-9dbb-5b592817f1bc).
- Berthé–Steiner–Thuswaldner, [AIF 69 (2019), 1347–1409](https://www.numdam.org/article/AIF_2019__69_3_1347_0.pdf),
  Theorem 3.1 and Conjecture 3.5; [JEMS 25 (2023), 4997–5057](https://www.irif.fr/~steiner/sadic5bis.pdf),
  Definition 2.3, Theorem 3.1, Remark 3.2 and Proposition 6.1.
  The October gate remains authoritative for the existing imported claims.

## Hypothesis correspondence

| Result | Exact scope and disposition |
|---|---|
| BP1, `Pisot.pisot : PisotConjecture` | Finite nonempty alphabet, nonerasing stationary morphism, rationally irreducible characteristic polynomial with a Pisot root. Positive Perron lengths and unique invariant shift probability are conclusions; shift and Perron roof flow have dense complex L2 eigenfunction spans. No unimodularity assumption. Conditional input to this repository until independently accepted. |
| BP2, `Pisot.transposedLetters : TransposedEstimate` | For each such morphism and positive Perron length vector, a finite positive constant C and epsilon in (0,1) are chosen before distinct letters and nonnegative depth. The coefficient 1-norm of the inflated lattice square equals twice the number of unmatched positioned labelled tiles and is at most C lambda^((1-epsilon)k). Conditional input, independently of the final BSW criterion. |
| BSW Theorem 3.1 | Given a Pisot-family substitution tiling with standing primitive, aperiodic and finite-local-complexity hypotheses, a periodic patch and an irrational relative shift in dimension one whose eventual interior coincidences are dense suffice for pure discrete flow spectrum. BP supplies a legal adjacent mixed pair, its irrational length ratio, and dense interior coincidence from BP2. Periodic test tilings themselves need not be legal. |
| BST23 Definition 2.3, Theorem 3.1, Remark 3.2 | A periodic Pisot point has a period composite whose characteristic polynomial is the minimal polynomial of a Pisot number. Faithfulness gives a periodic substitution realization with that incidence product. Under all the other theorem premises (positive algorithm, nonsingularity, measure Pisot condition, faithful realization, periodic point with positive range), BP1 would supply the spectral premise directly. A one-sided symbolic system is a factor of its stationary two-sided extension. |
| BST23 Proposition 6.1 | For the unimodular irreducible Pisot composite, pure discrete spectrum is equivalent to termination of the swap-seed balanced-pair algorithm with coincidence. The stationary BPA evidence remains independent calibration, not a necessary second proof of the spectral premise if BP1 is accepted. |
| BST19 Conjecture 3.5 | General recurrent, primitive, algebraically irreducible unimodular directive with balanced base language. Neither BP1 nor BP2 covers nonperiodic directives. BST19 Theorem 3.1 still needs its recurrence/balance hypotheses and geometric coincidence for the tiling conclusion. |

## Verification boundary

The inspected definitions in `Pisot/{Words,Dynamics,Geometry,Statement}.lean`
use actual words, row-convention incidence, actual legal bi-infinite shifts,
the suspension probability and genuine eigenfunction span. Transpose
(M_{BP}) to the column-convention incidence in this repository. The
source-pinned workflow checks the two endpoint types and prints their
transitive axiom dependencies. It reports no admitted proof and exactly five
special-purpose declarations in `Pisot/ExternalAxioms.lean`:

- `perronFrobenius`: dominant root and reachability give positivity and primitivity;
- `primitiveShift`: minimality and unique invariant probability;
- `cylinderFrequencies`: positive cylinder frequencies and eigenvector relation;
- `kronecker`: density of the real-time line on the torus;
- `periodicTilingCriterion`: the published BSW specialization.

BP2 uses the first four, not the fifth. The four classical inputs have the
expected mathematical forms; the BSW input was compared against the
published theorem. This audit found no defect in the inspected architecture.
It does not recheck every internal Lean declaration, independently compile the
pinned sources or substitute for specialist review. Literature inputs are not
ordinary Lean foundational axioms.

**Decision:** use BP1 and BP2 as explicitly conditional external premises.
Retain the existing finite certificates; no accepted claim is demoted or
promoted. Do not infer a solution of BST19 Conjecture 3.5 or a sign for the
second Lyapunov exponent. See the [transfer note](best-peres-sadic-transfer-2026-12-11.md).
