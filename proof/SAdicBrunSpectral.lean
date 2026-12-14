import SAdicBrunBlock
namespace BrunSpectral

open BrunBlock

abbrev V := Int × Int × Int
def total (v : V) : Int := v.1 + v.2.1 + v.2.2
def mass (v : V) : Int := max 0 v.1 + max 0 v.2.1 + max 0 v.2.2
def difference (a b : V) : V := (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)
def projectionNumerator (v c : V) : V :=
  (total c*v.1-total v*c.1,total c*v.2.1-total v*c.2.1,total c*v.2.2-total v*c.2.2)

def columns : List V := [(60,41,28),(28,19,13),(41,28,19)]
def actualColumns : List V := [0,1,2].map fun j =>
  (count (image word j) 0,count (image word j) 1,count (image word j) 2)

theorem columns_literal : columns = actualColumns := by decide
theorem common_initial : ([0,1,2].all fun j => (image word j).head? == some 0) = true := by decide
theorem column_positive (c : V) (hc : c ∈ columns) : 0 < c.1 ∧ 0 < c.2.1 ∧ 0 < c.2.2 := by
  simp [columns] at hc
  rcases hc with rfl|rfl|rfl <;> decide

def swapCheck : Bool :=
  columns.all fun c => columns.all fun a => columns.all fun b =>
    decide (5*mass (projectionNumerator (difference a b) c) ≤ total c)
theorem swap_checked : swapCheck = true := by decide
theorem swap_bound (a b c : V) (ha : a ∈ columns) (hb : b ∈ columns) (hc : c ∈ columns) :
    5*mass (projectionNumerator (difference a b) c) ≤ total c := by
  have h := List.all_eq_true.mp swap_checked c hc
  have h' := List.all_eq_true.mp h a ha
  exact of_decide_eq_true (List.all_eq_true.mp h' b hb)

def digitCheck (c : V) : Bool :=
  fastCompact.all fun (a,b,d,_) => decide (mass (projectionNumerator (a,b,d) c) ≤ total c)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem digit0 : digitCheck (60,41,28) = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem digit1 : digitCheck (28,19,13) = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem digit2 : digitCheck (41,28,19) = true := by decide

theorem digit_checked (c : V) (hc : c ∈ columns) : digitCheck c = true := by
  simp [columns] at hc
  rcases hc with rfl|rfl|rfl
  · exact digit0
  · exact digit1
  · exact digit2

-- Keep compiled tables opaque during abstraction to a symbolic prefix.
attribute [local irreducible] fastCompact compact table
theorem literal_digit_bound (p : List Nat) (i : Nat) (c : V)
    (hp : literal p i) (hc : c ∈ columns) :
    mass (projectionNumerator (count p 0,count p 1,count p 2) c) ≤ total c := by
  have h := digit_checked c hc
  unfold digitCheck at h
  rw [fast_eq] at h
  have he : (count p 0,count p 1,count p 2,i) ∈ compact := by
    unfold compact
    exact List.mem_map.mpr ⟨(p,i),literal_table p i hp,rfl⟩
  have hh := List.all_eq_true.mp h _ he
  exact of_decide_eq_true hh

theorem mass_subadditive (a b c x y z : Int) :
    mass (a+x,b+y,c+z) ≤ mass (a,b,c)+mass (x,y,z) := by
  simp only [mass]
  omega

/-- Exact multiplication of the projected bounds for any ordering of five
    blocks and one elementary gap. This is separate from the radius bound. -/
theorem projected_window (r0 r1 r2 r3 r4 r5 r6 : Int)
    (h : (5*r1 ≤ r0 ∧ 5*r2 ≤ r1 ∧ 5*r3 ≤ r2 ∧ 5*r4 ≤ r3 ∧ 5*r5 ≤ r4 ∧ r6 ≤ 3*r5) ∨
         (5*r1 ≤ r0 ∧ 5*r2 ≤ r1 ∧ 5*r3 ≤ r2 ∧ 5*r4 ≤ r3 ∧ r5 ≤ 3*r4 ∧ 5*r6 ≤ r5) ∨
         (5*r1 ≤ r0 ∧ 5*r2 ≤ r1 ∧ 5*r3 ≤ r2 ∧ r4 ≤ 3*r3 ∧ 5*r5 ≤ r4 ∧ 5*r6 ≤ r5) ∨
         (5*r1 ≤ r0 ∧ 5*r2 ≤ r1 ∧ r3 ≤ 3*r2 ∧ 5*r4 ≤ r3 ∧ 5*r5 ≤ r4 ∧ 5*r6 ≤ r5) ∨
         (5*r1 ≤ r0 ∧ r2 ≤ 3*r1 ∧ 5*r3 ≤ r2 ∧ 5*r4 ≤ r3 ∧ 5*r5 ≤ r4 ∧ 5*r6 ≤ r5) ∨
         (r1 ≤ 3*r0 ∧ 5*r2 ≤ r1 ∧ 5*r3 ≤ r2 ∧ 5*r4 ≤ r3 ∧ 5*r5 ≤ r4 ∧ 5*r6 ≤ r5)) :
    3125*r6 ≤ 3*r0 := by
  rcases h with h|h|h|h|h|h <;> omega

/-- Finite-only capture; no extension of a finite trace to an infinite one. -/
theorem finite_window_capture (r : Nat → Int) (K : Nat)
    (hK : r 0 ≤ (K : Int)) (hn : ∀ n ≤ K, 0 ≤ r n)
    (hs : ∀ n < K, 3125*r (n+1) ≤ 3072*r n) : r K = 0 := by
  have hb : ∀ n ≤ K, r n ≤ (K : Int)-(n : Int) := by
    intro n
    induction n with
    | zero => intro _; simpa using hK
    | succ n ih =>
      intro ht
      have hlt : n < K := by omega
      have hprev := ih (by omega)
      have hnon := hn n (by omega)
      have hnext := hn (n+1) ht
      have hstep := hs n hlt
      omega
  have h := hb K (by omega)
  have hnon := hn K (by omega)
  omega

theorem finite_literal_window_capture (f : Nat → Face) (K : Nat)
    (hK : (f 0).rad ≤ (K : Int))
    (h : ∀ n < K, ∃ (trace : Fin 7 → Face) (gap : Fin 6),
      WindowTrace trace gap ∧ trace 0 = f n ∧ trace 6 = f (n+1)) :
    (f K).x = 0 ∧ (f K).y = 0 ∧ (f K).z = 0 := by
  have hr : (f K).rad = 0 := by
    apply finite_window_capture (fun n => (f n).rad) K hK
    · intro n _
      exact radius_nonnegative _ _ _
    · intro n hn
      obtain ⟨trace,gap,ht,h0,h6⟩ := h n hn
      have hh := literal_window_scaled trace gap ht
      rw [h0,h6] at hh
      exact hh
  have hc := radius_cube (f K).x (f K).y (f K).z
  change radius (f K).x (f K).y (f K).z = 0 at hr
  rw [hr] at hc
  unfold cube at hc
  omega

/-- A partial elementary window costs at most a factor 3 per literal step. -/
theorem gap_fragment_bound (f : Nat → Face) (L : Nat) (R : Int)
    (hR : (f 0).rad ≤ R) (h : ∀ n < L, GapStep (f n) (f (n+1))) :
    (f L).rad ≤ (3 : Int)^L * R := by
  have hb : ∀ n ≤ L, (f n).rad ≤ (3 : Int)^n * R := by
    intro n
    induction n with
    | zero => intro _; simpa using hR
    | succ n ih =>
      intro hle
      have hs := gap_step_ratio _ _ (h n (by omega))
      have hp := ih (by omega)
      have hh := Int.mul_le_mul_of_nonneg_left hp (show (0 : Int) ≤ 3 by decide)
      have hle' : (f (n+1)).rad ≤ 3*((3 : Int)^n * R) := by omega
      change (f (n+1)).rad ≤ (3 : Int)^(n+1) * R
      rw [Int.pow_succ]
      simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using hle'
  exact hb L (by omega)

/-- Six transported literal proper digits, each bounded by 3. -/
theorem window_digit_bound (a b c d e f : Int)
    (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3)
    (hd : d ≤ 3) (he : e ≤ 3) (hf : f ≤ 3) :
    a+b+c+d+e+f ≤ 18 := by omega

theorem irreducibility_window_cutoff : (3 : Nat)^139 < 3125^19 := by decide

theorem geometric_series_constant : (18 : Int)*3125 < 19*(3125-3) := by decide

#print axioms gap_fragment_bound
#print axioms window_digit_bound
#print axioms geometric_series_constant
#print axioms irreducibility_window_cutoff

#print axioms columns_literal
#print axioms common_initial
#print axioms column_positive
#print axioms swap_bound
#print axioms digit0
#print axioms digit1
#print axioms digit2
#print axioms literal_digit_bound
#print axioms mass_subadditive
#print axioms projected_window
#print axioms finite_window_capture
#print axioms finite_literal_window_capture

end BrunSpectral
