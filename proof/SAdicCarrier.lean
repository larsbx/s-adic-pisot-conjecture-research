import SAdicMass
import SAdicDual

namespace SAdicCarrier

/-- Ordered occurrences, retaining the entire prefix rather than just its
    length or Parikh count. Repeated child labels remain distinct. -/
def occurrences {α : Type} : List α → List (List α × α)
  | [] => []
  | a :: as => ([],a) :: (occurrences as).map (fun (p,b) => (a::p,b))

theorem occurrence_complete {α : Type} (p s : List α) (i : α) :
    (p,i) ∈ occurrences (p ++ i :: s) := by
  induction p with
  | nil => simp [occurrences]
  | cons a p ih =>
    simp only [List.cons_append, occurrences, List.mem_cons, List.mem_map]
    exact Or.inr ⟨(p,i),ih,rfl⟩

theorem occurrence_sound {α : Type} (w p : List α) (i : α)
    (h : (p,i) ∈ occurrences w) : ∃ s, w = p ++ i :: s := by
  induction w generalizing p i with
  | nil => simp [occurrences] at h
  | cons a w ih =>
    simp only [occurrences, List.mem_cons, List.mem_map] at h
    rcases h with h | ⟨⟨q,b⟩,hq,he⟩
    · cases h
      exact ⟨w,rfl⟩
    · cases he
      obtain ⟨s,hs⟩ := ih q b hq
      exact ⟨s, by simp [hs]⟩

/-- The signed coordinate generator cannot prune an admissible extension. -/
theorem prefix_budget (p n P N B : Nat)
    (hp : p ≤ P) (hn : n ≤ N)
    (hmin : min P N ≤ B) (hP : P ≤ 2*B+1) (hN : N ≤ 2*B+1) :
    min p n ≤ B ∧ p ≤ 2*B+1 ∧ n ≤ 2*B+1 := by
  have h : min p n ≤ min P N := Nat.le_min.mpr
    ⟨Nat.le_trans (Nat.min_le_left _ _) hp, Nat.le_trans (Nat.min_le_right _ _) hn⟩
  omega

/-- A full coordinate extension lies in the generator's inclusive interval. -/
theorem coordinate_interval (p n : Nat) (a : Int) (R : Nat)
    (hp : (p : Int) + max a 0 ≤ R)
    (hn : (n : Int) + max (-a) 0 ≤ R) :
    (n : Int)-R ≤ a ∧ a ≤ (R : Int)-p := by
  have h1 : a ≤ max a 0 := Int.le_max_left _ _
  have h2 : -a ≤ max (-a) 0 := Int.le_max_left _ _
  omega

/-- In the scaled integer model each out-of-budget step strictly decreases
    mass. The scale is fixed across all steps. -/
theorem four_decrease (m next den : Nat) (h : 4*den < m)
    (step : 3876*next ≤ 2788*m+4275*den) : next < m := by omega

theorem five_decrease (m next den : Nat) (h : 8*den < m)
    (step : 129272*next ≤ 107576*m+166595*den) : next < m := by omega

theorem absorb (m : Nat → Nat) (B : Nat)
    (step : ∀ n, (m n ≤ B → m (n+1) ≤ B) ∧
                  (B < m n → m (n+1) < m n)) :
    ∀ n, m n ≤ B ∨ m n + n ≤ m 0 := by
  intro n
  induction n with
  | zero => exact Or.inr (by omega)
  | succ n ih =>
    by_cases h : m n ≤ B
    · exact Or.inl ((step n).1 h)
    · have hd := (step n).2 (by omega)
      rcases ih with h' | h'
      · contradiction
      · exact Or.inr (by omega)

theorem eventually_absorbed (m : Nat → Nat) (B : Nat)
    (step : ∀ n, (m n ≤ B → m (n+1) ≤ B) ∧
                  (B < m n → m (n+1) < m n))
    (n : Nat) (hn : m 0 < n) : m n ≤ B := by
  rcases absorb m B step n with h | h
  · exact h
  · omega

/-- A literal selected occurrence at height zero has the empty prefix
    whenever every nonempty prefix has positive height. -/
theorem origin_prefix {α : Type} (p : List α) (height : List α → Nat)
    (positive : ∀ q, q ≠ [] → 0 < height q)
    (selected : height p ≤ 0) : p = [] := by
  by_cases h : p = []
  · exact h
  · exfalso
    have hh := positive p h
    omega

/-- Rank certificate interface: every strict-to-strict edge decreases rank,
    and zero is absorbing. No requirement that spurious edges be realizable. -/
theorem rank_or_origin {α : Type} (a : Nat → α) (zero : α) (rank : α → Nat)
    (absorbZero : ∀ n, a n = zero → a (n+1) = zero)
    (decrease : ∀ n, a n ≠ zero → a (n+1) ≠ zero →
      rank (a (n+1)) < rank (a n)) :
    ∀ n, a n = zero ∨ rank (a n) + n ≤ rank (a 0) := by
  intro n
  induction n with
  | zero => exact Or.inr (by omega)
  | succ n ih =>
    by_cases hz : a (n+1) = zero
    · exact Or.inl hz
    · have hp : a n ≠ zero := fun h => hz (absorbZero n h)
      have hd := decrease n hp hz
      rcases ih with h | h
      · contradiction
      · exact Or.inr (by omega)

theorem bounded_rank_capture {α : Type} (a : Nat → α) (zero : α)
    (rank : α → Nat) (K : Nat) (hbound : rank (a 0) < K)
    (absorbZero : ∀ n, a n = zero → a (n+1) = zero)
    (decrease : ∀ n, a n ≠ zero → a (n+1) ≠ zero →
      rank (a (n+1)) < rank (a n)) :
    a K = zero := by
  rcases rank_or_origin a zero rank absorbZero decrease K with h | h
  · exact h
  · omega

/-- Negative strong coincidence at the word level: each elementary image
    ends in its active letter, with an empty suffix. -/
theorem elementary_common_final {α : Type} [DecidableEq α] (s j : α) :
    ∃ p, SAdicMass.arImage s j = p ++ [s] := by
  by_cases h : j = s
  · subst j
    exact ⟨[],by simp [SAdicMass.arImage]⟩
  · exact ⟨[j],by simp [SAdicMass.arImage,h]⟩

theorem expanded_common_final {α : Type} [DecidableEq α] (s : α)
    (w : List α) (hw : w ≠ []) :
    ∃ p, w.flatMap (SAdicMass.arImage s) = p ++ [s] := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    by_cases h : w = []
    · subst w
      simpa using elementary_common_final s a
    · obtain ⟨p,hp⟩ := ih h
      exact ⟨SAdicMass.arImage s a ++ p, by simp [List.flatMap_cons,hp,List.append_assoc]⟩

/-- Actual half-open selection determines the occurrence ordinal in the
    same literal word used for the carrier edge. -/
theorem selected_ordinal {α : Type} (w p s : List α) (i : α)
    (length : α → Nat) (h : Nat) (literal : w = p ++ i :: s)
    (lo : (p.map length).sum ≤ h)
    (hi : h < (p.map length).sum + length i) :
    SAdicDual.locate (w.map length) h = some p.length := by
  rw [literal, List.map_append, List.map_cons]
  have hh := SAdicDual.locate_of_prefix (p.map length) (s.map length)
    (length i) h lo hi
  simpa using hh

/-- The graph uses literal occurrences of a word, not arbitrary Parikh digits.
    A selected decomposition gives an edge if the endpoint is in support. -/
def literalEdge {α β : Type} (word : α → List α)
    (ancestor : β → List α → α → β) (support : β → Prop)
    (j : α) (y x : β) : Prop :=
  ∃ p i, (p,i) ∈ occurrences (word j) ∧
    x = ancestor y p i ∧ support x

theorem selected_edge {α β : Type} (word : α → List α)
    (ancestor : β → List α → α → β) (support : β → Prop)
    (j i : α) (p s : List α) (y x : β)
    (literal : word j = p ++ i :: s) (coord : x = ancestor y p i)
    (inside : support x) : literalEdge word ancestor support j y x := by
  refine ⟨p,i,?_,coord,inside⟩
  rw [literal]
  exact occurrence_complete p s i

/-- Convert a finite segment of an actual reverse path to the existing
    erosion relation under the explicit edge-coverage hypothesis. -/
theorem segment_strict {α : Type} (a : Nat → α) (E : α → α → Prop)
    (S : α → Prop) (n k : Nat)
    (edges : ∀ t, E (a t) (a (t+1)))
    (strict : ∀ t, k ≤ t → t ≤ k+n → S (a t)) :
    SAdicMass.strictPath E S n (a k) := by
  induction n generalizing k with
  | zero => exact strict k (by omega) (by omega)
  | succ n ih =>
    refine ⟨strict k (by omega) (by omega),a (k+1),edges k,?_⟩
    exact ih (k+1) (fun t hlo hhi => strict t (by omega) (by omega))

theorem zero_persists {α : Type} (a : Nat → α) (z : α)
    (absorbZero : ∀ t, a t = z → a (t+1) = z)
    (k n : Nat) (h : a k = z) : a (k+n) = z := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    exact absorbZero (k+n) ih

theorem erosion_capture {α : Type} (a : Nat → α) (E : α → α → Prop)
    (z : α) (n k : Nat)
    (edges : ∀ t, E (a t) (a (t+1)))
    (absorbZero : ∀ t, a t = z → a (t+1) = z)
    (empty : ∀ x, ¬ SAdicMass.survives E (fun x => x ≠ z) n x) :
    a (k+n) = z := by
  by_cases hz : a (k+n) = z
  · exact hz
  · exfalso
    apply SAdicMass.empty_erosion_excludes E (fun x => x ≠ z) n empty (a k)
    apply segment_strict a E (fun x => x ≠ z) n k edges
    intro t _ ht h
    have hp := zero_persists a z absorbZero t (k+n-t) h
    have he : t+(k+n-t) = k+n := by omega
    rw [he] at hp
    exact hz hp

/-- Controls: repeated occurrences, missing labels, and the strict boundary. -/
example : occurrences ([1,1,2] : List Nat) =
    [([],1),([1],1),([1,1],2)] := by decide
example : ¬ ([1],2) ∈ occurrences ([1,1,2] : List Nat) := by decide
example : ¬ (0 : Int) < 0 := by decide

end SAdicCarrier

#print axioms SAdicCarrier.occurrence_complete
#print axioms SAdicCarrier.occurrence_sound
#print axioms SAdicCarrier.prefix_budget
#print axioms SAdicCarrier.coordinate_interval
#print axioms SAdicCarrier.four_decrease
#print axioms SAdicCarrier.five_decrease
#print axioms SAdicCarrier.absorb
#print axioms SAdicCarrier.eventually_absorbed
#print axioms SAdicCarrier.origin_prefix
#print axioms SAdicCarrier.rank_or_origin
#print axioms SAdicCarrier.bounded_rank_capture
#print axioms SAdicCarrier.elementary_common_final
#print axioms SAdicCarrier.expanded_common_final

#print axioms SAdicCarrier.selected_edge
#print axioms SAdicCarrier.segment_strict
#print axioms SAdicCarrier.zero_persists
#print axioms SAdicCarrier.erosion_capture

#print axioms SAdicCarrier.selected_ordinal
