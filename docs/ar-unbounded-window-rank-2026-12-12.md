# Geometric finiteness for right-Arnoux–Rauzy directives by a signed integer rank

**Status:** repository proof of the all-dimension discrete origin-cover
statement; the actual integer face, literal-word and infinite-prefix
correspondence is checked in Lean. The spectral consequence below is a
written theorem conditional on the stated return-tail balance hypothesis
and verified literature inputs. Independent finite controls are regressions,
not premises of the rank proof. No claim of literature novelty is made.

Base: main `a7ee84d7d14b6c87878030b64727bbbddf3d7e88` (PR #26).
This replaces the *need* for the finite-carrier route in the right-AR
geometric-finiteness argument; it does not discard earlier evidence,
change its numerical receipts, or generalize the uniform balance constants.

## 1. The result

For a finite alphabet of size $d\ge2$, use the elementary right-AR
substitutions
$$
\alpha_s(s)=s,\qquad \alpha_s(j)=js\quad(j\ne s).
$$
Assume each letter occurs infinitely often in the directive. There is no
assumption about the maximum gap between letters, the order of the letters,
recurrence of the directive as a word, or balance.

**Theorem (origin cover).** For every nonnegative integer $K$, there is
a cutoff $n_0$ such that for every $n\ge n_0$, every integer labelled
face $[y,j]$ in the upper discrete plane
$$
0\le \mathbf 1^T M_{[0,n)}y < \mathbf 1^T M_{[0,n)}e_j,
\qquad |y_k|\le K\quad(0\le k<d),
$$
is a descendant of **some** origin face $[0,i]$ under the literal
dual substitution of the prefix $\alpha_{s_0}\cdots\alpha_{s_{n-1}}$.

Equivalently, for the actual word image $\alpha_{[0,n)}(j)$, there
are a prefix $p$, a selected child $i$, and a suffix $q$ with
$$
\alpha_{[0,n)}(j)=piq,\qquad M_{[0,n)}y=\ell(p),
$$
where $\ell(p)$ denotes the letter-count column. The conclusion does
not demand the same label $i$ for every upper face.

A sufficient cutoff is the end of $4dK+4$ consecutive complete
windows, where complete means containing every letter at least once.
The windows can have arbitrary finite lengths; after the cutoff an
arbitrary unfinished window can follow.

The argument uses a different integer rank from a bound on projected
frequency discrepancy. In particular, geometric finiteness here does
not require a projected contracting norm, a positive cone bound, a
finite signed-mass carrier, or an alphabet-size-dependent enumeration.

## 2. Literal elementary descent and its rank

Fix a positive lower length row $u$, and an upper face $[y,j]$.
Let $P=\sum_k\max(y_k,0)$, $N=\sum_k\max(-y_k,0)$,
$t=P-N$, and $b=y_j$. The incidence matrix of $\alpha_s$
replaces the $s$-coordinate by $t$ and leaves the others unchanged.
Call the resulting vector $z=M_s y$. The upper row is $uM_s$.

The actual ancestor uses the unique literal child whose half-open
height interval contains $h=uM_sy$:

* First child: $[z,j]$, with empty prefix.
* Second child, only if $s\ne j$ and $h\ge u_j$:
  $[z-e_j,s]$, with prefix $j$.

The upper and lower slab inequalities give exactly these choices.
In particular, equality at the first-child right boundary selects the
second child, not both.

For a valid face in any positive integer slab, either $P,N>0$,
or $N=0$ and $b=0$. If $P=0$ then a negative coordinate would
give negative height. If $N=0$, a positive labelled coordinate is
at least one and gives height at least $u_j$, violating the strict
right boundary.

Define the rank
$$
R(y,j)=4\bigl(\min(P,N)-\mathbf 1_{b>0}\bigr)+\phi(P,N,b),
$$
where the phase is the following integer.

| Phase | Total | Label coordinate | $\phi$ | Rank |
|---|---|---|---:|---:|
| A | $t>0$ | $b\le0$ | 3 | $4N+3$ |
| B | $t>0$ | $b>0$ | 2 | $4N-2$ |
| C | $t\le0$ | $b>0$ | 1 | $4P-3$ |
| D | $t\le0$ | $b\le0$ | 0 | $4P$ |

On a slab face this rank is nonnegative. Zero-coordinate faces have
rank zero; nonzero slab faces have positive rank. If $|y_k|\le K$
then $R(y,j)\le4dK+3$.

## 3. Why complete windows force progress

Write $a=y_s$, $x^+=\max(x,0)$, and $x^-=\max(-x,0)$.
The first child changes the two masses to
$$
P'=P-a^++t^+,\qquad N'=N-a^-+t^-,
$$
with new labelled value $b'=b$ for $s\ne j$ and $b'=t$
otherwise. The second child additionally subtracts one from $b$,
so its mass corrections are $(b-1)^+-b^+$ and
$(b-1)^--b^-$, and its new label is $s$, with $b'=t$.

Substitute these formulas into the rank. The following elementary
integer checks are recorded as Lean theorems `first_other`,
`first_label` and `second_child`:

1. If $t>0$, replacing $a$ by $t$ cannot increase negative
   mass. Second-child subtraction increases negative mass by at
   most one, and only when $b\le0$; the new labelled value
   $t>0$ then subtracts that one in the rank. If the corrected
   mass is unchanged, the new phase is at most the old phase.
2. If $t\le0$, replacing $a$ by $t$ cannot increase positive
   mass. For the second child or a first child on the active label,
   loss of the positive-label correction requires $b>0$;
   positive mass then decreases by at least one. Whenever the
   new total becomes strictly positive, its smaller mass is
   strictly less than its positive mass. Otherwise the phase
   cannot increase when the corrected mass is unchanged.

Consequently every elementary literal ancestor step has
(R_{\rm next}\le R\), even before slab filtering.

Equality implies the same phase (the four phases are distinct
residues modulo four). In a constant-rank path started from a
nonzero slab face, there is a protected coordinate that cannot
be selected as the active letter:

* In A and C, select the labelled coordinate. A second child or a
  first child active on this label sets the new labelled value to
  $t$, changing the phase. Thus equality forces a first child
  on another letter and leaves the label fixed.
* In B, select any negative coordinate; one exists by the slab
  condition. Equality fixes $N$ and the phase. With positive
  total and positive old label, neither elementary branch can
  preserve $N$ if the active coordinate is negative. The second
  child only decrements a positive old labelled coordinate. The
  protected negative coordinate stays untouched.
* In D, select any positive coordinate; one exists because the
  face is nonzero and has nonnegative height. Equality fixes
  $P$ and the phase. With nonpositive total and nonpositive
  old label, neither branch can preserve $P$ on an active
  positive coordinate. The second child only decrements a
  nonpositive old labelled coordinate. The protected positive
  coordinate stays untouched.

Thus while the rank remains equal, the *same* protected coordinate
is never active. A complete window must activate that coordinate.
Its endpoints cannot have equal rank if the starting face is
nonzero. A nonzero starting face therefore loses at least one
integer rank per complete reverse window. Zero coordinates are
absorbing: height zero selects the empty prefix in each step.

Start with a face in the radius-$K$ cube. Its rank is at most
$4dK+3$. Any incomplete trailing window is nonincreasing under
reverse descent, and every complete reverse window strictly decreases
the rank until zero. After $4dK+4$ complete windows, the ancestor
coordinates must be zero.

Since the alphabet is finite and every letter occurs arbitrarily
late, from each starting point there is a finite complete subsequent
window. Repeat this construction $4dK+4$ times and take its endpoint
as the cutoff. For every later prefix, reverse descent first consumes
its unfinished tail, then all those complete windows. No uniform
bound on their lengths enters this argument.

## 4. Kernel correspondence and source binding

`proof/SAdicARRank.lean` uses actual vectors `Vector Int d`,
labels `Fin d`, exact signed sums, positive integer rows, and literal
first/second occurrences. The theorem hierarchy is:

| Endpoint | Meaning |
|---|---|
| `step_nonincrease` | Rank cannot increase at either literal elementary branch. |
| `protected_step`, `complete_trace_drop` | Equal-rank protection is persistent; complete words force a strict drop from a live face. |
| `slab_admissible`, `dot_first`, `dot_second`, `select_slab` | The actual row and half-open choice preserve the necessary slab. |
| `complete_prefix_cube` | Origin coordinates for a prefix with enough variable complete windows and any suffix. |
| `act_parikh`, `actWord_literal_matrix`, `row_image_length` | Matrix action is the literal incidence action; prefix length rows are the actual composite-image lengths. |
| `literal_descent`, `literal_origin_cover` | An actual ordered composite prefix gives the coordinate identity, including the selected child label. |
| `eventual_origin_cover` | For an infinite directive with arbitrarily late occurrences of each label, eventual whole-cube cover at every later prefix. |
| `eventual_dual_origin_cover` | Inverse-incidence form: each upper face is an actual inverse Parikh column of a selected prefix, in the origin union. |

The last endpoint quantifies over the infinite directive and every
later prefix and upper slab face; no graph-exhaustion or certificate
completeness hypothesis is hidden in it. The actual matrix-action
and length-row endpoints bind the integer model to the substitution
convention on every integer vector, not just basis vectors. The elementary integer inverse replaces its active coordinate by twice
that coordinate minus the total. Its two-sided inverse identities and
their composition are Lean theorems. Thus the literal origin identity
is equivalent to the inverse-Parikh-column definition of dual-origin
membership, without an unverified matrix-inverse operation.

This is geometric finiteness in the sense of BST19 §2.11: integer
cubes contain every fixed-radius Euclidean ball, and the cutoff
works at all later depths. This identification is a written
interpretation of the integer theorem, not a Lean import of BST19's
analytic definitions.

## 5. Written spectral consequence

Use the literature verified in PR #26 and the source gate:

* Every complete AR block has a positive incidence matrix: form
  the product by left multiplying its elementary matrices in reverse
  directive order. Every row becomes positive the first time its
  elementary letter is active, since the diagonal stays at least one,
  and no entry in a row decreases. Every tail admits a
  complete block. This supplies primitivity.
* Avila–Delecroix, Theorem 1, [*Some monoids of Pisot matrices*](https://arxiv.org/pdf/1506.03692):
  primitive fully subtractive products are Pisot, in all dimensions.
  The transposed incidence convention reverses product order but
  preserves characteristic roots. Unimodularity and the Pisot
  inequality imply irreducibility: any proper integer factor
  omitting the dominant root would have a nonzero integer constant
  term of absolute value less than one. From each fixed start all
  sufficiently long products contain every letter, giving
  algebraic irreducibility.
* Each elementary word ends with the active letter, so its trailing
  suffix after that letter is empty. This establishes **negative**
  strong coincidence, as already proved at the word level in
  `SAdicCarrier.lean`. Positive strong coincidence is not needed.
* [BST19](https://www.numdam.org/article/AIF_2019__69_3_1347_0.pdf)
  Lemma 5.9 derives PRICE if, for every prefix length $\ell$,
  a copy of the initial prefix returns at a position $n>1$ and
  its end tail $L^{(n+\ell)}$ is $C$-balanced with a single
  constant $C$ for these returns. Under this hypothesis,
  Proposition 7.10 with Remark 7.11 gives tiling from geometric
  finiteness and negative strong coincidence. Theorem 3.1 then
  gives the measurable toral conjugacy and pure discrete spectrum.

**Conditional spectral corollary.** In every finite dimension,
right-AR directives with each letter recurring arbitrarily late
and the uniform return-tail balance hypothesis of BST19 Theorem 3.1
have pure discrete symbolic spectrum. In particular, every
recurrent right-AR directive with bounded gaps between occurrences
of each letter satisfies the balance premise by the earlier
all-dimension $4H2^H$ bound in the permutation-mass note.

This corollary is not an end-to-end Lean spectral theorem. The
unbounded-gap geometry alone does not imply spectrum: BST19 §3.2
records unbalanced and weakly mixing AR examples. Balance of the
base language alone is not substituted for the required uniform
return-tail balance; that implication remains an obligation for
the weaker conjectural regime. Conjecture 3.5 for arbitrary
unimodular S-adic directives remains open in this work.

## 6. Independent controls and next obligation

The exact Python proof-plane regressions use the existing literal
incidence and direct composite-prefix oracle:

* 160150 elementary literal occurrence cases, including 68596
  equal-rank live-source cases, from vectors in $[-2,2]^d$ for
  $d=2,3,4,5$.
* 3764 labelled slab faces in materialized mixed complete images
  for $d=2,\ldots,7$, checked against the independent hierarchical
  direct-ancestor oracle.
* All labelled unit-cube faces after $4d+4$ mixed, repeated-letter
  complete windows followed by 71 identical letters: counts
  4, 18, 65, 230, 775, 2555 for $d=2,\ldots,7$ (3647 total), zero failures.

Controls distinguish assumptions from conclusions. An elementary
first-child right-boundary equality selects the second literal child;
the upper slab right boundary is rejected. With only label
0 repeated 40 times, the valid binary face $[(1,0),1]$ has nonzero
ancestor $[(1,-1),0]$. Complete windows cannot be omitted.

The first three-letter Brun substitution in the repository,
$(0,12,2)$, supplies a literal rank-increase control. With lower
row $(1,1,1)$, upper row $(1,2,1)$, face $[(-2,1,0),0]$
has height zero. Its literal first child is $[(-2,1,1),0]$;
both are valid in their respective slabs, but the rank rises
from 4 to 8. Lean checks this exact integer control independently
of the Python test. This does not refute Brun geometric finiteness.
It rules out transferring the right-AR elementary rank unchanged
to general S-adic substitutions.

The next load-bearing obligations are to derive or otherwise
replace uniform return-tail balance under base balance for the
right-AR conjectural class, and to find a suitable different
rank, block rank, or literal contracting certificate for other
directive families (in particular Brun). The prior finite
carrier route remains available as a method to investigate such families. The real projected
balance and external spectral machinery still require further
formalization if an end-to-end Lean theorem is desired.
