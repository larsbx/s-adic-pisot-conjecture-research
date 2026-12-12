import Lean
import Std

namespace SAdicDual

/-! Half-open selection of the unique literal child in a positive-length
image. The finite list contains the actual ordered child lengths. -/

def locate : List Nat → Nat → Option Nat
  | [], _ => none
  | a :: as, h => if h < a then some 0 else (locate as (h-a)).map Nat.succ

theorem half_open_exists (ws : List Nat) (h : Nat) (hh : h < ws.sum) :
    ∃ pre post : List Nat, ∃ child : Nat,
      ws = pre ++ child :: post ∧ pre.sum ≤ h ∧ h < pre.sum + child := by
  induction ws generalizing h with
  | nil => simp at hh
  | cons a as ih =>
    by_cases ha : h < a
    · exact ⟨[], as, a, rfl, by simp, by simpa using ha⟩
    · have hr : h-a < as.sum := by
        simp only [List.sum_cons] at hh
        omega
      rcases ih (h-a) hr with ⟨pre,post,child,he,hlo,hhi⟩
      refine ⟨a :: pre,post,child,?_,?_,?_⟩
      · simp [he]
      · simp only [List.sum_cons]
        omega
      · simp only [List.sum_cons]
        omega

theorem locate_of_prefix (pre post : List Nat) (child h : Nat)
    (hlo : pre.sum ≤ h) (hhi : h < pre.sum + child) :
    locate (pre ++ child :: post) h = some pre.length := by
  induction pre generalizing h with
  | nil =>
    have hc : h < child := by simpa using hhi
    simp [locate, hc]
  | cons a pre ih =>
    simp only [List.sum_cons] at hlo hhi
    have ha : ¬ h < a := by omega
    have hlo' : pre.sum ≤ h-a := by omega
    have hhi' : h-a < pre.sum+child := by omega
    simp [locate, ha, ih (h-a) hlo' hhi']

theorem unique_ordinal (ws pre post pre' post' : List Nat) (child child' h : Nat)
    (he : ws = pre ++ child :: post) (he' : ws = pre' ++ child' :: post')
    (hlo : pre.sum ≤ h) (hhi : h < pre.sum+child)
    (hlo' : pre'.sum ≤ h) (hhi' : h < pre'.sum+child') :
    pre.length = pre'.length := by
  have h1 : locate ws h = some pre.length := by
    rw [he]
    exact locate_of_prefix pre post child h hlo hhi
  have h2 : locate ws h = some pre'.length := by
    rw [he']
    exact locate_of_prefix pre' post' child' h hlo' hhi'
  exact Option.some.inj (h1.symm.trans h2)

theorem locate_total (ws : List Nat) (h : Nat) (hh : h < ws.sum) :
    ∃ r, locate ws h = some r := by
  rcases half_open_exists ws h hh with ⟨pre,post,child,he,hlo,hhi⟩
  refine ⟨pre.length, ?_⟩
  rw [he]
  exact locate_of_prefix pre post child h hlo hhi

/-- The ancestor height after subtracting the actual chosen prefix. -/
theorem ancestor_in_slab (upper prefixHeight child : Int)
    (hlo : prefixHeight ≤ upper) (hhi : upper < prefixHeight+child) :
    0 ≤ upper-prefixHeight ∧ upper-prefixHeight < child := by omega

/-- Cross-multiplied coordinate bound once the projected and longitudinal
bounds have been proved; no division or numerical eigenvector is used. -/
theorem cube_radius_numerator (lo hi C H p t v : Nat)
    (hp : p ≤ C) (hv : v ≤ p+t)
    (ht : lo*t ≤ hi+H*(hi-lo)) :
    lo*v ≤ C*lo+hi+H*(hi-lo) := by
  have h1 := Nat.mul_le_mul_left lo hv
  rw [Nat.mul_add] at h1
  have h2 := Nat.mul_le_mul_left lo hp
  have h3 := Nat.add_le_add h2 ht
  have h4 := Nat.le_trans h1 h3
  simpa [Nat.mul_comm, Nat.add_assoc] using h4

end SAdicDual

#print axioms SAdicDual.half_open_exists
#print axioms SAdicDual.locate_of_prefix
#print axioms SAdicDual.unique_ordinal
#print axioms SAdicDual.locate_total
#print axioms SAdicDual.ancestor_in_slab
#print axioms SAdicDual.cube_radius_numerator

namespace SAdicDual

/-- Two nested literal occurrence intervals give the interval of their
expanded composite prefix. The hypotheses refer to the same selected height. -/
theorem nested_prefix_interval (h outer inner width : Int)
    (hlower : inner ≤ h - outer)
    (hupper : h - outer < inner + width) :
    outer + inner ≤ h ∧ h < outer + inner + width ∧
      h - (outer + inner) = (h - outer) - inner := by omega

/-- Coordinatewise composition, given the actual linear image of the
selected outer prefix. This is the additive coordinate identity, not
a proof that an arbitrary proposed prefix is literal. -/
theorem composite_coordinate (imageY imagePrefix innerPrefix lowerX : Int)
    (h : lowerX = imageY - imagePrefix) :
    lowerX - innerPrefix = imageY - (imagePrefix + innerPrefix) := by omega

end SAdicDual

#print axioms SAdicDual.nested_prefix_interval
#print axioms SAdicDual.composite_coordinate

namespace SAdicDual

/-- Literal window concatenation: a selection in the suffix is shifted
by exactly the number of preceding children, with the weighted height
reduced by their total length. -/
theorem locate_append_suffix (pre tail : List Nat) (h r : Nat)
    (hr : locate tail r = some h) :
    locate (pre ++ tail) (pre.sum + r) = some (pre.length + h) := by
  induction pre with
  | nil => simpa using hr
  | cons a pre ih =>
    simp only [List.cons_append, List.sum_cons, List.length_cons]
    have hn : ¬ a + pre.sum + r < a := by omega
    have he : a + pre.sum + r - a = pre.sum + r := by omega
    simp only [locate, if_neg hn, he, ih, Option.map_some]; congr 1; omega

end SAdicDual

#print axioms SAdicDual.locate_append_suffix

namespace SAdicDual

def swap23 (i : Fin 4) : Fin 4 :=
  if i = 2 then 3 else if i = 3 then 2 else i

theorem swap23_involutive : ∀ i : Fin 4, swap23 (swap23 i) = i := by decide

/-- Right AR elementary literal image. -/
def arImage (s j : Fin 4) : List (Fin 4) :=
  if j = s then [j] else [j,s]

theorem swap23_arImage :
    ∀ s j : Fin 4, (arImage s j).map swap23 =
      arImage (swap23 s) (swap23 j) := by decide

theorem swap23_blocks :
    ([0,1,2,3] : List (Fin 4)).map swap23 = [0,1,3,2] ∧
    ([0,1,3,2] : List (Fin 4)).map swap23 = [0,1,2,3] := by decide

/-- Finite ordered word relabeling, using the literal elementary image. -/
theorem swap23_expand (s : Fin 4) (w : List (Fin 4)) :
    (w.flatMap (arImage s)).map swap23 =
      (w.map swap23).flatMap (arImage (swap23 s)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp [List.flatMap_cons, swap23_arImage, ih]

/-- Window grouping does not change an ordered deterministic descent. -/
theorem descent_append {F L : Type} (step : F → L → F)
    (face : F) (upper lower : List L) :
    (upper ++ lower).foldl step face =
      lower.foldl step (upper.foldl step face) := by
  exact List.foldl_append

end SAdicDual

#print axioms SAdicDual.swap23_involutive
#print axioms SAdicDual.swap23_arImage
#print axioms SAdicDual.swap23_blocks
#print axioms SAdicDual.swap23_expand
#print axioms SAdicDual.descent_append

namespace SAdicDual

def relabel (v : Fin 4 → Int) (i : Fin 4) : Int := v (swap23 i)

def dot4 (u v : Fin 4 → Int) : Int :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

theorem relabel_dot (u v : Fin 4 → Int) :
    dot4 (relabel u) (relabel v) = dot4 u v := by
  have h0 : swap23 0 = 0 := by decide
  have h1 : swap23 1 = 1 := by decide
  have h2 : swap23 2 = 3 := by decide
  have h3 : swap23 3 = 2 := by decide
  simp only [dot4, relabel, h0, h1, h2, h3]
  omega

theorem relabel_slab (u v : Fin 4 → Int) (j : Fin 4) :
    (0 ≤ dot4 (relabel u) (relabel v) ∧
      dot4 (relabel u) (relabel v) < relabel u (swap23 j)) ↔
    (0 ≤ dot4 u v ∧ dot4 u v < u j) := by
  simp [relabel_dot, relabel, swap23_involutive j]

theorem relabel_cube (x c : Fin 4 → Int) (R : Int) :
    (∀ j, -R ≤ relabel x j - relabel c j ∧ relabel x j - relabel c j ≤ R) ↔
    (∀ j, -R ≤ x j - c j ∧ x j - c j ≤ R) := by
  constructor
  · intro h j
    simpa [relabel, swap23_involutive j] using h (swap23 j)
  · intro h j
    exact h (swap23 j)

end SAdicDual

#print axioms SAdicDual.relabel_dot
#print axioms SAdicDual.relabel_slab
#print axioms SAdicDual.relabel_cube

namespace SAdicDual

theorem swap23_eq (a b : Fin 4) : swap23 a = swap23 b ↔ a = b := by
  constructor
  · intro h
    have h' := congrArg swap23 h
    simpa [swap23_involutive a, swap23_involutive b] using h'
  · intro h
    rw [h]

def sum4 (x : Fin 4 → Int) := x 0 + x 1 + x 2 + x 3

theorem relabel_sum (x : Fin 4 → Int) : sum4 (relabel x) = sum4 x := by
  have h0 : swap23 0 = 0 := by decide
  have h1 : swap23 1 = 1 := by decide
  have h2 : swap23 2 = 3 := by decide
  have h3 : swap23 3 = 2 := by decide
  simp only [sum4, relabel, h0, h1, h2, h3]
  omega

def replaceCoord (x : Fin 4 → Int) (s : Fin 4) (v : Int) : Fin 4 → Int :=
  fun i => if i = s then v else x i

theorem relabel_replace (x : Fin 4 → Int) (s : Fin 4) (v : Int) :
    relabel (replaceCoord x s v) = replaceCoord (relabel x) (swap23 s) v := by
  funext i
  have h : swap23 i = s ↔ i = swap23 s := by
    rw [← swap23_involutive s, swap23_eq, swap23_involutive s]
  simp [relabel, replaceCoord, h]

def arCoord (s : Fin 4) (x : Fin 4 → Int) : Fin 4 → Int :=
  replaceCoord x s (sum4 x)

theorem relabel_arCoord (s : Fin 4) (x : Fin 4 → Int) :
    relabel (arCoord s x) = arCoord (swap23 s) (relabel x) := by
  simp [arCoord, relabel_replace, relabel_sum]

/-- The native elementary dual step, with literal second-child selection.
    Slab validation is separate; this transition is restricted to valid faces. -/
def dualStep (s : Fin 4) (u : Fin 4 → Int) (x : Fin 4 → Int) (j : Fin 4) (h : Int) :
    (Fin 4 → Int) × Fin 4 × Int :=
  let y := arCoord s x
  if j ≠ s ∧ u j ≤ h then
    (replaceCoord y j (y j - 1), s, h - u j)
  else (y, j, h)

theorem relabel_dualStep (s : Fin 4) (u x : Fin 4 → Int) (j : Fin 4) (h : Int) :
    dualStep (swap23 s) (relabel u) (relabel x) (swap23 j) h =
      let (y,k,r) := dualStep s u x j h
      (relabel y, swap23 k, r) := by
  have hu : relabel u (swap23 j) = u j := by simp [relabel, swap23_involutive j]
  have hx : arCoord (swap23 s) (relabel x) (swap23 j) = arCoord s x j := by
    rw [← relabel_arCoord]
    simp [relabel, swap23_involutive j]
  have hc : (swap23 j ≠ swap23 s ∧ u j ≤ h) ↔ (j ≠ s ∧ u j ≤ h) := by
    exact and_congr (not_congr (swap23_eq j s)) Iff.rfl
  by_cases hp : j ≠ s ∧ u j ≤ h
  · have hp' := hc.mpr hp
    unfold dualStep
    dsimp only
    rw [hu, if_pos hp', if_pos hp, hx]
    simp [relabel_replace, relabel_arCoord]
  · have hp' : ¬ (swap23 j ≠ swap23 s ∧ u j ≤ h) := fun z => hp (hc.mp z)
    unfold dualStep
    dsimp only
    rw [hu, if_neg hp', if_neg hp]
    simp [relabel_arCoord]

end SAdicDual

#print axioms SAdicDual.swap23_eq
#print axioms SAdicDual.relabel_sum
#print axioms SAdicDual.relabel_replace
#print axioms SAdicDual.relabel_arCoord
#print axioms SAdicDual.relabel_dualStep

namespace SAdicDual

abbrev DualFace := (Fin 4 → Int) × Fin 4 × Int
abbrev DualWindow := List (Fin 4 × (Fin 4 → Int))

def relabelFace (f : DualFace) : DualFace := (relabel f.1, swap23 f.2.1, f.2.2)

def descend (f : DualFace) (w : DualWindow) : DualFace :=
  w.foldl (fun a t => dualStep t.1 t.2 a.1 a.2.1 a.2.2) f

theorem descend_windows (f : DualFace) (upper lower : DualWindow) :
    descend f (upper ++ lower) = descend (descend f upper) lower := by
  exact List.foldl_append

theorem descend_relabel (f : DualFace) (w : DualWindow) :
    descend (relabelFace f) (w.map fun t => (swap23 t.1, relabel t.2)) =
      relabelFace (descend f w) := by
  induction w generalizing f with
  | nil => rfl
  | cons t w ih =>
    simp only [descend, List.map_cons, List.foldl_cons]
    have hs := relabel_dualStep t.1 t.2 f.1 f.2.1 f.2.2
    change dualStep (swap23 t.1) (relabel t.2) (relabel f.1) (swap23 f.2.1) f.2.2 =
      relabelFace (dualStep t.1 t.2 f.1 f.2.1 f.2.2) at hs
    change _ = _
    rw [show dualStep (swap23 t.1) (relabel t.2) (relabelFace f).1 (relabelFace f).2.1 (relabelFace f).2.2 =
      relabelFace (dualStep t.1 t.2 f.1 f.2.1 f.2.2) from hs]
    exact ih (dualStep t.1 t.2 f.1 f.2.1 f.2.2)

end SAdicDual

#print axioms SAdicDual.descend_windows
#print axioms SAdicDual.descend_relabel

namespace SAdicDual

def nextRow (s : Fin 4) (u : Fin 4 → Int) : Fin 4 → Int :=
  fun j => if j = s then u j else u j + u s

theorem relabel_nextRow (s : Fin 4) (u : Fin 4 → Int) :
    relabel (nextRow s u) = nextRow (swap23 s) (relabel u) := by
  funext j
  have h : swap23 j = s ↔ j = swap23 s := by
    rw [← swap23_involutive s, swap23_eq, swap23_involutive s]
  simp [relabel, nextRow, h, swap23_involutive s]

end SAdicDual

#print axioms SAdicDual.relabel_nextRow
