# Bridge note: Sturmian Hamiltonians and two-letter directive sequences

**Status:** bridge note only. It registers no claim in `CLAIMS.md`, changes no status in `claim_governance.toml`, and imports no literature statement: nothing below has passed a `docs/literature-gate-*.md` and nothing below may be used as a premise here. It records a structural parallel so that it is not rediscovered.

## The parallel

A Sturmian subshift of slope `alpha = [0; a_1, a_2, ...]` is the two-letter S-adic system whose directive sequence is read off the continued fraction: the partial quotient `a_k` says how many times one of two elementary substitutions is applied at step `k`. The Fibonacci substitution is the stationary case `a_k = 1`.

The discrete Schrödinger operator with a Sturmian potential of coupling `lam` has transfer matrices over the same directive sequence [BIST89]:

```text
M_(k+1) = M_(k-1) M_k^(a_(k+1))
```

So the two programmes run two cocycles over one base:

| | This repository | Sturmian Hamiltonians |
| --- | --- | --- |
| Base | directive sequence (Brun, Selmer; `d >= 3`) | continued fraction of `alpha` (`d = 2`) |
| Cocycle | incidence matrices, nonnegative integer | transfer matrices, SL2 over `Q[E]` |
| Stationary case | a single substitution (PSC) | the Fibonacci trace map [KKT83], [S87] |
| Invariant carried along | Pisot condition on the Lyapunov spectrum | the Fricke–Vogt invariant `tr(M_k M_(k-1) M_k^-1 M_(k-1)^-1) = lam^2 + 2` |
| Question | pure discrete spectrum of the shift | the spectrum of the operator, a Cantor set of zero measure [BIST89] |

On traces, with `x = tr(M_k)`, `y = tr(M_(k-1))`, `z = tr(M_(k-1) M_k)`, the step with partial quotient `a` is

```text
tr(M_(k-1) M_k^a) = U_(a-1)(x) z - U_(a-2)(x) y,
U_(-1) = 0,  U_0 = 1,  U_(n+1) = x U_n - U_(n-1)
```

from `M^a = U_(a-1)(x) M - U_(a-2)(x) I` for `M` in SL2 of trace `x`. For `a = 1` this is the Fibonacci recurrence.

## What is and is not shared

- **Shared:** the base dynamics, and in the stationary case the substitution itself. The `d = 2` S-adic Pisot statement is the classical one that a Sturmian shift is a rotation; it is not a result of this repository.
- **Not shared:** the two spectra are different objects (the Koopman spectrum of the shift here, the spectrum of an operator on `l^2(Z)` there), and the invariants are unrelated. Theorem S, Corollary S′ and Theorem C′ are statements for `d >= 4` and say nothing about any Schrödinger operator. No analogue of the trace map is known to this note for `d >= 3` directive sequences, and none is proposed.

## Exact code elsewhere in the estate

`docs/fibonacci-hamiltonian-band-edges-spec.md` in `larsbx/finite-math-kernels` (branch `ccr-75105a60-8qpajw`, commit `9791f98`; not on `main` at the time of writing) covers the stationary case only: the Fibonacci trace polynomials over `Q` and certified rational enclosures of the bands of their periodic approximants. Extending it to a general partial-quotient sequence would use the Chebyshev step above; that is not specified and not implemented, and it would belong in `finite-math-kernels`, not in `kernel/sadic/`.

## References

- [KKT83] M. Kohmoto, L. P. Kadanoff and C. Tang, "Localization problem in one dimension: mapping and escape", Phys. Rev. Lett. 50 (1983) 1870–1872. https://doi.org/10.1103/PhysRevLett.50.1870
- [S87] A. Sütő, "The spectrum of a quasiperiodic Schrödinger operator", Comm. Math. Phys. 111 (1987) 409–415. https://doi.org/10.1007/BF01238906
- [BIST89] J. Bellissard, B. Iochum, E. Scoppola and D. Testard, "Spectral properties of one dimensional quasi-crystals", Comm. Math. Phys. 125 (1989) 527–543. https://doi.org/10.1007/BF01218415
