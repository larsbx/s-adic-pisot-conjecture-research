# s-adic-pisot-conjecture-research

Research programme on the S-adic Pisot conjecture. It builds on the exact
infrastructure of
[`pisot-substitution-conjecture-research`](https://github.com/larsbx/pisot-substitution-conjecture-research)
and [`finite-math-kernels`](https://github.com/larsbx/finite-math-kernels).

**Status:** the S-adic Pisot conjecture is **open**. The repository's results are listed in `CLAIMS.md`. The main ones are Theorem S (a.e. pure discrete spectrum for Selmer with four coordinates) with Corollary S′ (bounded remainder sets for every word), Theorem C′ (for Brun with `5 ≤ d ≤ 10` only the Pisot condition is missing), and the finite-domain censuses. The roadmap of open fronts is [`docs/METHODOLOGY.md`](docs/METHODOLOGY.md) §6.

**December 2026 update:** see the [Best–Peres source gate](docs/literature-gate-2026-12-11-best-peres.md) and [S-adic transfer](docs/best-peres-sadic-transfer-2026-12-11.md). The proposed stationary solution simplifies the periodic-point route conditionally; the nonstationary conjecture remains open. A uniform block-matching certificate gives a new sufficient target for T1/T2. See the [uniform Arnoux–Rauzy block certificate](docs/ar-block-uniform-coincidence-2026-12-11.md) for all concatenations of 012/021, including nonperiodic block selections, with a bounded finite uniform balanced-pair graph.

The [general variable-window transfer and Lean proof plane](docs/general-sadic-coincidence-2026-12-11.md) separate the valid weighted coincidence criterion from the binary Sturmian obstruction to a universal fixed depth.

The [four-letter dual variable-window proof](docs/ar4-variable-dual-coincidence-2026-12-11.md) gives a complete finite-to-geometric criterion and a recurrent nonstationary 0123/0132 subfamily with an exact initial-prefix dual capture, Rauzy tiling and pure discrete spectrum under its stated scope.

Start with [`docs/METHODOLOGY.md`](docs/METHODOLOGY.md). It gives the general
method for attacking a generalization from an existing programme (phases G0–G7
and their invariant rules), and §5 instantiates it for this repository.

Then read:

- [`docs/literature-gate-2026-10-09.md`](docs/literature-gate-2026-10-09.md):
  exact hypotheses of the imported results, and the per-algorithm,
  per-dimension status matrix;
- [`CLAIMS.md`](CLAIMS.md): the claim register;
- [`docs/sadic-kernel-g2-slice.md`](docs/sadic-kernel-g2-slice.md): the exact
  Mojo kernel `kernel/sadic/` (directive shifts, checked incidence cocycle,
  positive blocks, Hilbert cross-ratio bound, balance lower bounds) and its
  Python oracle;
- [`docs/sadic-kernel-g2-spectrum.md`](docs/sadic-kernel-g2-spectrum.md):
  exact irreducibility and Pisot certificates, periodic points, and the `ι`
  regression against the PSC corpus;
- [`docs/sadic-g3-brun4-census.md`](docs/sadic-g3-brun4-census.md): replication
  of BST23's Brun `d = 4` certificate, and the periodic-point census;
- [`docs/sadic-g6-brun-higher-census.md`](docs/sadic-g6-brun-higher-census.md):
  Brun in every dimension. Every primitive composite is in the mirror Barge
  class (Theorem B). For `d = 5, 6, 7` only the Pisot condition is missing,
  with a balanced-pair certificate per dimension (Theorem C). Every such Pisot point also has symbolic pure discrete spectrum
  (Corollary B″), so for every `5 ≤ d ≤ 10` the Pisot condition is the only
  missing input (Theorem C′). Census for `d = 5, 6`;
- [`docs/selmer4-pure-discrete-spectrum.md`](docs/selmer4-pure-discrete-spectrum.md):
  Theorem S, a.e. pure discrete spectrum for the sorted Selmer algorithm with
  four coordinates. It rests on BST21's computer-assisted Pisot condition,
  the full-branch Lemma F, and one balanced-pair witness. Corollary S′ adds
  bounded remainder sets for every finite word (BST23 Theorem 3.8).
- [`docs/brun-pisot-condition.md`](docs/brun-pisot-condition.md): what an
  unconditional Brun proof still needs. The Pisot condition is proved for
  `d = 3, 4` and open for `5 ≤ d ≤ 10`. The file also gives exact density
  brackets (Lemma D) and the cost of the known rigorous method at `d = 5`.
- [`docs/t1-uniform-overlap-finiteness.md`](docs/t1-uniform-overlap-finiteness.md):
  the swap-walk and uniform overlap bounds (T1), and the finite pool of
  overlap types at selected PRICE return depths (T1′). The all-depth
  extension remains open.
- [`docs/all-depth-bounded-anchors.md`](docs/all-depth-bounded-anchors.md):
  a conditional all-depth bound using balanced positive-suffix anchors,
  and the obstruction that bounded gaps in growing prefix returns force
  periodicity. The anchor condition is an additional assumption.

Layout and authority: [`ARCHITECTURE.md`](ARCHITECTURE.md). Working rules and
the pre-push checks: [`AGENTS.md`](AGENTS.md).
