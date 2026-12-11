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
