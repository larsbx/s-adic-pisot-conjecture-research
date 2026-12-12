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
