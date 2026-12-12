import Lean
import Std

namespace SAdicMass

/-- Common mass and one-sided remaining mass of a pair of nonnegative
    distributions, stored in corresponding coordinates. -/
def leftMass : List (Nat × Nat) → Nat
  | [] => 0
  | (a,_) :: xs => a + leftMass xs

def commonMass : List (Nat × Nat) → Nat
  | [] => 0
  | (a,b) :: xs => min a b + commonMass xs

def unmatched : List (Nat × Nat) → Nat
  | [] => 0
  | (a,b) :: xs => (a-b) + unmatched xs

theorem cancel_partition (xs : List (Nat × Nat)) :
    unmatched xs + commonMass xs = leftMass xs := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    rcases z with ⟨a,b⟩
    simp only [unmatched, commonMass, leftMass]
    have h := Nat.sub_add_min_cancel a b
    omega

theorem unmatched_nonexpanding (xs : List (Nat × Nat)) (den : Nat)
    (hm : leftMass xs = den) : unmatched xs ≤ den := by
  have h := cancel_partition xs
  omega

theorem unmatched_with_common (xs : List (Nat × Nat)) (den overlap : Nat)
    (hm : leftMass xs = den) (ho : overlap ≤ commonMass xs) :
    unmatched xs ≤ den-overlap := by
  have h := cancel_partition xs
  omega

theorem mass_append (as bs : List (Nat × Nat)) :
    leftMass (as++bs) = leftMass as + leftMass bs ∧
    commonMass (as++bs) = commonMass as + commonMass bs := by
  induction as with
  | nil => simp [leftMass, commonMass]
  | cons z as ih =>
    rcases z with ⟨a,b⟩
    simp only [List.cons_append,leftMass,commonMass,ih.1,ih.2]
    omega

theorem atom_free (xs : List Nat) :
    leftMass (xs.map fun a => (a,0)) = xs.sum ∧
    commonMass (xs.map fun a => (a,0)) = 0 := by
  induction xs with
  | nil => simp [leftMass,commonMass]
  | cons a xs ih =>
    simp [leftMass,commonMass,ih.1,ih.2]

/-- At the first active coordinate of a swap, one probability atom is
    redistributed; the opposite atom has not moved. Its overlap is the
    entry f_j of the new distribution (all values share denominator den). -/
theorem first_active_swap (pre post : List Nat) (fj den : Nat)
    (hs : pre.sum + fj + post.sum = den) :
    let xs := (pre.map fun a => (a,0)) ++ [(fj,den)] ++ (post.map fun a => (a,0))
    commonMass xs = fj ∧ unmatched xs = den-fj := by
  dsimp only
  have hp := atom_free pre
  have hq := atom_free post
  have hj : fj ≤ den := by omega
  have hm : leftMass ((pre.map fun a => (a,0)) ++ [(fj,den)] ++ (post.map fun a => (a,0))) = den := by
    rw [(mass_append _ _).1, (mass_append _ _).1, hp.1, hq.1]
    simp only [leftMass]
    omega
  have hc : commonMass ((pre.map fun a => (a,0)) ++ [(fj,den)] ++ (post.map fun a => (a,0))) = fj := by
    rw [(mass_append _ _).2, (mass_append _ _).2, hp.2, hq.2]
    simp [commonMass, Nat.min_eq_left hj]
  have h := cancel_partition ((pre.map fun a => (a,0)) ++ [(fj,den)] ++ (post.map fun a => (a,0)))
  exact ⟨hc, by omega⟩

/-- Transporting a shared nonnegative subdistribution and two residuals
    preserves at least the transported shared mass in their overlap. -/
def shared : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (c,_,_) :: xs => c + shared xs

def transported : List (Nat × Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (c,l,r) :: xs => (c+l,c+r) :: transported xs

theorem shared_survives (xs : List (Nat × Nat × Nat)) :
    shared xs ≤ commonMass (transported xs) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons z xs ih =>
    rcases z with ⟨c,l,r⟩
    simp only [shared,transported,commonMass]
    have h : c ≤ min (c+l) (c+r) := Nat.le_min.mpr ⟨by omega,by omega⟩
    omega

/-- AR on a zero-sum vector deletes the active coordinate in the raw
    incidence image; the new raw sum is minus that coordinate. -/
theorem ar_raw_sum (pre post : List Int) (a : Int)
    (h : pre.sum + a + post.sum = 0) : pre.sum + post.sum = -a := by omega

/-- Cross-multiplied projected coordinate: the deleted signed coordinate
    is redistributed according to the coherent frequency column. -/
theorem projected_redistribution (pre post : List Int) (a raw den f : Int)
    (h : pre.sum + a + post.sum = 0) :
    den*raw - f*(pre.sum+post.sum) = den*raw + a*f := by
  rw [ar_raw_sum pre post a h, Int.mul_neg, Int.mul_comm f a]
  omega

end SAdicMass

#print axioms SAdicMass.cancel_partition
#print axioms SAdicMass.unmatched_nonexpanding
#print axioms SAdicMass.unmatched_with_common
#print axioms SAdicMass.mass_append
#print axioms SAdicMass.atom_free
#print axioms SAdicMass.first_active_swap
#print axioms SAdicMass.shared_survives
#print axioms SAdicMass.ar_raw_sum
#print axioms SAdicMass.projected_redistribution

namespace SAdicMass

def pos (x : Int) := max x 0
def neg (x : Int) := max (-x) 0

theorem ratio_coordinate (lo u x : Int) (hl : lo ≤ u) (hu : u ≤ 2*lo) :
    lo*(pos x-2*neg x) ≤ u*x ∧ u*x ≤ lo*(2*pos x-neg x) := by
  by_cases hx : 0 ≤ x
  · have hn : -x ≤ 0 := by omega
    simp only [pos,neg,Int.max_eq_left hx,Int.max_eq_right hn,Int.mul_zero,Int.sub_zero]
    exact ⟨Int.mul_le_mul_of_nonneg_right hl hx,
      by simpa [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using
        (Int.mul_le_mul_of_nonneg_right hu hx)⟩
  · have hn : 0 ≤ -x := by omega
    have hxp : x ≤ 0 := by omega
    simp only [pos,neg,Int.max_eq_right hxp,Int.max_eq_left hn,Int.mul_zero,Int.zero_sub,Int.mul_neg,Int.neg_neg]
    constructor
    · simpa [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using
        (Int.mul_le_mul_of_nonpos_right hu hxp)
    · exact Int.mul_le_mul_of_nonpos_right hl hxp

def dot : List (Int × Int) → Int
  | [] => 0
  | (u,x)::xs => u*x+dot xs

def positive : List (Int × Int) → Int
  | [] => 0
  | (_,x)::xs => pos x+positive xs

def negative : List (Int × Int) → Int
  | [] => 0
  | (_,x)::xs => neg x+negative xs

theorem ratio_dot (xs : List (Int × Int)) (lo : Int)
    (h : ∀ z ∈ xs, lo ≤ z.1 ∧ z.1 ≤ 2*lo) :
    lo*(positive xs-2*negative xs) ≤ dot xs ∧
      dot xs ≤ lo*(2*positive xs-negative xs) := by
  induction xs with
  | nil => simp [dot,positive,negative]
  | cons z xs ih =>
    rcases z with ⟨u,x⟩
    have hz := h (u,x) (by simp)
    have ht := ih (fun z hz => h z (by simp [hz]))
    have hc := ratio_coordinate lo u x hz.1 hz.2
    simp only [dot,positive,negative,Int.mul_add,Int.mul_sub]
    constructor <;> simp only [Int.mul_sub] at hc ht <;> omega

theorem slab_filter_nonnegative (xs : List (Int × Int)) (lo : Int)
    (hl : 0 < lo) (h : ∀ z ∈ xs, lo ≤ z.1 ∧ z.1 ≤ 2*lo)
    (hs : 0 ≤ dot xs) : negative xs ≤ 2*positive xs := by
  have hb := (ratio_dot xs lo h).2
  by_cases hgood : negative xs ≤ 2*positive xs
  · exact hgood
  · have hp : 0 > 2*positive xs-negative xs := by omega
    have hn := Int.mul_lt_mul_of_pos_left hp hl
    simp only [Int.mul_zero] at hn
    omega

theorem slab_filter_strict (xs : List (Int × Int)) (lo : Int)
    (hl : 0 < lo) (h : ∀ z ∈ xs, lo ≤ z.1 ∧ z.1 ≤ 2*lo)
    (hs : dot xs < 0) : positive xs < 2*negative xs := by
  have hb := (ratio_dot xs lo h).1
  by_cases hgood : positive xs < 2*negative xs
  · exact hgood
  · have hp : 0 ≤ positive xs-2*negative xs := by omega
    have hn := Int.mul_nonneg (by omega : 0 ≤ lo) hp
    omega

/-- A sound graph erosion: a real strict path must survive every
    corresponding finite pass, even if the graph has extra edges. -/
def strictPath {α : Type} (E : α → α → Prop) (S : α → Prop) : Nat → α → Prop
  | 0, a => S a
  | n+1, a => S a ∧ ∃ b, E a b ∧ strictPath E S n b

def survives {α : Type} (E : α → α → Prop) (S : α → Prop) : Nat → α → Prop
  | 0, a => S a
  | n+1, a => survives E S n a ∧ ∃ b, E a b ∧ survives E S n b

theorem strict_path_shorten {α : Type} (E : α → α → Prop) (S : α → Prop)
    (n : Nat) (a : α) (h : strictPath E S (n+1) a) : strictPath E S n a := by
  induction n generalizing a with
  | zero => exact h.1
  | succ n ih =>
    rcases h with ⟨ha,b,heb,hb⟩
    exact ⟨ha,b,heb,ih b hb⟩

theorem survives_of_path {α : Type} (E : α → α → Prop) (S : α → Prop)
    (n : Nat) (a : α) (h : strictPath E S n a) : survives E S n a := by
  induction n generalizing a with
  | zero => exact h
  | succ n ih =>
    have ha := strict_path_shorten E S n a h
    rcases h with ⟨_,b,heb,hb⟩
    exact ⟨ih a ha,b,heb,ih b hb⟩

theorem empty_erosion_excludes {α : Type} (E : α → α → Prop) (S : α → Prop)
    (n : Nat) (h : ∀ a, ¬ survives E S n a) (a : α) :
    ¬ strictPath E S n a := by
  intro hp
  exact h a (survives_of_path E S n a hp)

end SAdicMass

#print axioms SAdicMass.ratio_coordinate
#print axioms SAdicMass.ratio_dot
#print axioms SAdicMass.slab_filter_nonnegative
#print axioms SAdicMass.slab_filter_strict
#print axioms SAdicMass.strict_path_shorten
#print axioms SAdicMass.survives_of_path
#print axioms SAdicMass.empty_erosion_excludes

namespace SAdicMass

/-- Cross-multiplied invariant for the certified d=4 mass budget.
    Numerators have the same positive scaling denominator. -/
theorem four_mass_invariant (m next den : Nat)
    (hm : m ≤ 4*den)
    (hstep : 3876*next ≤ 2788*m+4275*den) :
    next ≤ 4*den := by omega

def arImage {α : Type} [DecidableEq α] (s j : α) : List α :=
  if j = s then [j] else [j,s]

theorem literal_relabel {α β : Type} [DecidableEq α] [DecidableEq β]
    (p : α → β) (inj : ∀ x y, p x = p y ↔ x = y) (s j : α) :
    (arImage s j).map p = arImage (p s) (p j) := by
  by_cases hj : j = s
  · simp [arImage,hj]
  · have h : p j ≠ p s := fun e => hj ((inj j s).mp e)
    simp [arImage,hj,h]

theorem expand_relabel {α β : Type} [DecidableEq α] [DecidableEq β]
    (p : α → β) (inj : ∀ x y, p x = p y ↔ x = y) (s : α) (w : List α) :
    (w.flatMap (arImage s)).map p =
      (w.map p).flatMap (arImage (p s)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp [List.flatMap_cons,literal_relabel p inj,ih]

end SAdicMass

#print axioms SAdicMass.four_mass_invariant
#print axioms SAdicMass.literal_relabel
#print axioms SAdicMass.expand_relabel

namespace SAdicMass

theorem five_mass_invariant (m next den : Nat)
    (hm : m ≤ 8*den)
    (hstep : 129272*next ≤ 107576*m+166595*den) :
    next ≤ 8*den := by omega

/-- Once the smaller signed mass is bounded, the two slab inequalities
    bound the larger. This justifies pruning the coordinate-prefix tree. -/
theorem signed_budget_filter (P N B : Nat)
    (hmin : min P N ≤ B) (hlo : N ≤ 2*P) (hhi : P ≤ 2*N+1) :
    P ≤ 2*B+1 ∧ N ≤ 2*B+1 := by
  by_cases h : P ≤ N
  · rw [Nat.min_eq_left h] at hmin
    omega
  · have h' : N ≤ P := by omega
    rw [Nat.min_eq_right h'] at hmin
    omega

end SAdicMass

#print axioms SAdicMass.five_mass_invariant
#print axioms SAdicMass.signed_budget_filter
