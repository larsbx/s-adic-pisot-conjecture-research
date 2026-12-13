import Lean
import Std

namespace SAdicARRank

def pos (x : Int) := max x 0
def neg (x : Int) := max (-x) 0
def mass (f : Int → Int) (xs : List Int) : Int := (xs.map f).sum

theorem mass_set (f : Int → Int) (xs : List Int) (i : Nat)
    (hi : i < xs.length) (v : Int) :
    mass f (xs.set i v) = mass f xs - f xs[i] + f v := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => simp [mass]; omega
    | succ i =>
      have hi' : i < as.length := by simpa using hi
      have h := ih i hi'
      simp only [List.set_cons_succ, mass, List.map_cons, List.sum_cons, List.getElem_cons_succ] at *
      omega

theorem sum_signed (xs : List Int) : xs.sum = mass pos xs - mass neg xs := by
  induction xs with
  | nil => simp [mass]
  | cons a as ih =>
    simp only [mass, List.map_cons, List.sum_cons] at *
    have ha : a = pos a - neg a := by unfold pos neg; omega
    omega

theorem mass_nonneg (f : Int → Int) (hf : ∀ x, 0 ≤ f x) (xs : List Int) :
    0 ≤ mass f xs := by
  induction xs with
  | nil => simp [mass]
  | cons a as ih =>
    simp only [mass, List.map_cons, List.sum_cons] at *
    have := hf a
    omega

theorem mass_witness (f : Int → Int) (xs : List Int) (h : 0 < mass f xs) :
    ∃ a ∈ xs, 0 < f a := by
  induction xs with
  | nil => simp [mass] at h
  | cons a as ih =>
    simp only [mass, List.map_cons, List.sum_cons] at *
    by_cases ha : 0 < f a
    · exact ⟨a, by simp, ha⟩
    · obtain ⟨b,hb,hfb⟩ := ih (by omega)
      exact ⟨b, by simp [hb], hfb⟩

structure Face (d : Nat) where
  coord : Vector Int d
  label : Fin d

def Face.P (x : Face d) := mass pos x.coord.toList
def Face.N (x : Face d) := mass neg x.coord.toList
def Face.at (x : Face d) (i : Fin d) := x.coord[i.val]
def Face.b (x : Face d) := x.at x.label

/-- The four residues distinguish the sign of the total and labelled coordinate. -/
def phase (P N b : Int) : Int :=
  if P > N then if b > 0 then 2 else 3
  else if b > 0 then 1 else 0

/-- Four times the signed-minimum mass, corrected by the positive-label
    indicator, plus the phase. This uses no dimension or carrier budget. -/
def rank (P N b : Int) : Int :=
  if P > N then if b > 0 then 4*N-2 else 4*N+3
  else if b > 0 then 4*P-3 else 4*P

def Face.rank (x : Face d) := SAdicARRank.rank x.P x.N x.b
def Face.phase (x : Face d) := SAdicARRank.phase x.P x.N x.b

theorem phase_eq_of_rank_eq (P N b P' N' b' : Int)
    (h : rank P N b = rank P' N' b') :
    phase P N b = phase P' N' b' := by
  unfold rank phase at *
  omega

theorem first_other (P N a b : Int) :
    rank (P-pos a+pos (P-N)) (N-neg a+neg (P-N)) b ≤ rank P N b := by
  unfold rank pos neg
  omega

theorem first_label (P N b : Int) :
    rank (P-pos b+pos (P-N)) (N-neg b+neg (P-N)) (P-N) ≤ rank P N b := by
  unfold rank pos neg
  omega

theorem second_child (P N a b : Int) :
    rank (P-pos a+pos (P-N)-pos b+pos (b-1))
         (N-neg a+neg (P-N)-neg b+neg (b-1)) (P-N) ≤ rank P N b := by
  unfold rank pos neg
  omega

def Face.first (x : Face d) (s : Fin d) : Face d :=
  ⟨x.coord.set s.val (x.P-x.N) s.isLt, x.label⟩

def Face.second (x : Face d) (s : Fin d) : Face d :=
  ⟨(x.coord.set s.val (x.P-x.N) s.isLt).set x.label.val (x.b-1) x.label.isLt, s⟩

-- The two literal occurrences in the right-AR image j or j s.
inductive Step : Fin d → Face d → Face d → Prop
  | first (x : Face d) (s : Fin d) : Step s x (x.first s)
  | second (x : Face d) (s : Fin d) (hne : s ≠ x.label) : Step s x (x.second s)

theorem vector_mass_set (f : Int → Int) (v : Vector Int d) (s : Fin d) (t : Int) :
    mass f (v.set s.val t s.isLt).toList = mass f v.toList - f v[s.val] + f t := by
  rw [Vector.toList_set]
  rw [mass_set f v.toList s.val (by simp) t, Vector.getElem_toList]

theorem first_P (x : Face d) (s : Fin d) :
    (x.first s).P = x.P-pos (x.at s)+pos (x.P-x.N) := by
  exact vector_mass_set pos x.coord s (x.P-x.N)

theorem first_N (x : Face d) (s : Fin d) :
    (x.first s).N = x.N-neg (x.at s)+neg (x.P-x.N) := by
  exact vector_mass_set neg x.coord s (x.P-x.N)

theorem first_at (x : Face d) (s k : Fin d) :
    (x.first s).at k = if s=k then x.P-x.N else x.at k := by
  have he : (s.val = k.val) = (s=k) := propext Fin.val_inj
  simp only [Face.first, Face.at, Vector.getElem_set, he]

theorem first_b (x : Face d) (s : Fin d) :
    (x.first s).b = if s=x.label then x.P-x.N else x.b := by
  exact first_at x s x.label

theorem second_at (x : Face d) (s k : Fin d) :
    (x.second s).at k = if x.label=k then x.b-1 else if s=k then x.P-x.N else x.at k := by
  have he : (s.val = k.val) = (s=k) := propext Fin.val_inj
  have hj : (x.label.val = k.val) = (x.label=k) := propext Fin.val_inj
  simp only [Face.second, Face.at, Vector.getElem_set, he, hj]

theorem second_mass (f : Int → Int) (x : Face d) (s : Fin d) (h : s ≠ x.label) :
    mass f (x.second s).coord.toList =
      mass f x.coord.toList - f (x.at s) + f (x.P-x.N) - f x.b + f (x.b-1) := by
  change mass f ((x.first s).coord.set x.label.val (x.b-1) x.label.isLt).toList = _
  rw [vector_mass_set]
  change mass f (x.coord.set s.val (x.P-x.N) s.isLt).toList - f ((x.first s).at x.label) + _ = _
  rw [vector_mass_set, first_at, if_neg h]
  rfl

theorem second_b (x : Face d) (s : Fin d) (h : s ≠ x.label) :
    (x.second s).b = x.P-x.N := by
  change (x.second s).at s = _
  rw [second_at, if_neg (Ne.symm h), if_pos rfl]

theorem step_nonincrease {x y : Face d} {s : Fin d} (h : Step s x y) :
    y.rank ≤ x.rank := by
  cases h with
  | first x s =>
    simp only [Face.rank, first_P, first_N, first_b]
    by_cases he : s=x.label
    · subst s
      rw [if_pos rfl]
      exact first_label x.P x.N x.b
    · rw [if_neg he]
      exact first_other x.P x.N (x.at s) x.b
  | second x s hne =>
    simp only [Face.rank, Face.P, Face.N, second_mass pos x s hne, second_mass neg x s hne,
      second_b x s hne]
    exact second_child x.P x.N (x.at s) x.b

theorem first_eq_label_forbidden (P N b : Int)
    (hphase : phase P N b = 3 ∨ phase P N b = 1)
    (he : rank (P-pos b+pos (P-N)) (N-neg b+neg (P-N)) (P-N) =
      rank P N b) : False := by
  have h := phase_eq_of_rank_eq _ _ _ _ _ _ he
  unfold phase at *
  omega

theorem second_eq_label_forbidden (P N a b : Int)
    (hphase : phase P N b = 3 ∨ phase P N b = 1)
    (he : rank (P-pos a+pos (P-N)-pos b+pos (b-1))
      (N-neg a+neg (P-N)-neg b+neg (b-1)) (P-N) = rank P N b) : False := by
  have h := phase_eq_of_rank_eq _ _ _ _ _ _ he
  unfold phase at *
  omega

theorem first_eq_positive_total (P N a b z : Int)
    (hphase : phase P N b = 2)
    (he : rank (P-pos a+pos (P-N)) (N-neg a+neg (P-N)) z = rank P N b) :
    0 ≤ a := by
  have h := phase_eq_of_rank_eq _ _ _ _ _ _ he
  unfold rank phase pos neg at *
  omega

theorem first_eq_nonpositive_total (P N a b z : Int)
    (hphase : phase P N b = 0)
    (he : rank (P-pos a+pos (P-N)) (N-neg a+neg (P-N)) z = rank P N b) :
    a ≤ 0 := by
  have h := phase_eq_of_rank_eq _ _ _ _ _ _ he
  unfold rank phase pos neg at *
  omega

theorem second_eq_positive_total (P N a b : Int)
    (hphase : phase P N b = 2)
    (he : rank (P-pos a+pos (P-N)-pos b+pos (b-1))
      (N-neg a+neg (P-N)-neg b+neg (b-1)) (P-N) = rank P N b) :
    0 ≤ a ∧ 0 < b := by
  have h := phase_eq_of_rank_eq _ _ _ _ _ _ he
  unfold rank phase pos neg at *
  omega

theorem second_eq_nonpositive_total (P N a b : Int)
    (hphase : phase P N b = 0)
    (he : rank (P-pos a+pos (P-N)-pos b+pos (b-1))
      (N-neg a+neg (P-N)-neg b+neg (b-1)) (P-N) = rank P N b) :
    a ≤ 0 ∧ b ≤ 0 := by
  have h := phase_eq_of_rank_eq _ _ _ _ _ _ he
  unfold rank phase pos neg at *
  omega

def Face.admissible (x : Face d) : Prop :=
  (0 < x.P ∧ 0 < x.N) ∨ (x.N = 0 ∧ x.b = 0)

def Face.live (x : Face d) : Prop := x.admissible ∧ 0 < x.P

theorem face_mass_nonneg (x : Face d) : 0 ≤ x.P ∧ 0 ≤ x.N := by
  exact ⟨mass_nonneg _ (fun _ => by unfold pos; omega) _, mass_nonneg _ (fun _ => by unfold neg; omega) _⟩

theorem face_rank_nonneg (x : Face d) (h : x.admissible) : 0 ≤ x.rank := by
  have hn := face_mass_nonneg x
  unfold Face.admissible at h
  unfold Face.rank rank
  omega

theorem positive_coordinate (x : Face d) (h : 0 < x.P) :
    ∃ k : Fin d, 0 < x.at k := by
  obtain ⟨a,ha,hpos⟩ := mass_witness pos x.coord.toList h
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp ha
  rw [Vector.getElem_toList] at he
  have hk' : k < d := by simpa using hk
  refine ⟨⟨k, hk'⟩, ?_⟩
  change 0 < x.coord[k]
  rw [he]
  unfold pos at hpos
  omega

theorem negative_coordinate (x : Face d) (h : 0 < x.N) :
    ∃ k : Fin d, x.at k < 0 := by
  obtain ⟨a,ha,hneg⟩ := mass_witness neg x.coord.toList h
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp ha
  rw [Vector.getElem_toList] at he
  have hk' : k < d := by simpa using hk
  refine ⟨⟨k, hk'⟩, ?_⟩
  change x.coord[k] < 0
  rw [he]
  unfold neg at hneg
  omega

-- A protected coordinate is tied to the phase, not to a bounded carrier.
inductive Protected (x : Face d) : Fin d → Prop
  | label (h : x.phase = 3 ∨ x.phase = 1) : Protected x x.label
  | negative (k : Fin d) (hp : x.phase = 2) (hn : x.at k < 0) : Protected x k
  | positive (k : Fin d) (hp : x.phase = 0) (hn : 0 < x.at k) : Protected x k

theorem protected_exists (x : Face d) (h : x.live) : ∃ k, Protected x k := by
  by_cases hL : x.phase = 3 ∨ x.phase = 1
  · exact ⟨x.label, .label hL⟩
  by_cases hB : x.phase = 2
  · have hb : 0 < x.b := by unfold Face.phase phase at hB; omega
    have hn : 0 < x.N := by
      have ha := h.1
      unfold Face.admissible at ha
      omega
    obtain ⟨k,hk⟩ := negative_coordinate x hn
    exact ⟨k, .negative k hB hk⟩
  · have hD : x.phase = 0 := by unfold Face.phase phase at *; omega
    obtain ⟨k,hk⟩ := positive_coordinate x h.2
    exact ⟨k, .positive k hD hk⟩

theorem protected_step {x y : Face d} {s k : Fin d} (h : Step s x y)
    (heq : y.rank = x.rank) (hk : Protected x k) :
    s ≠ k ∧ Protected y k := by
  have hp : y.phase = x.phase := phase_eq_of_rank_eq _ _ _ _ _ _ heq
  cases h with
  | first x s =>
    have hr := heq
    simp only [Face.rank, first_P, first_N, first_b] at hr
    cases hk with
    | label hL =>
      have hs : s ≠ x.label := by
        intro h
        subst s
        rw [if_pos rfl] at hr
        exact first_eq_label_forbidden _ _ _ hL hr
      exact ⟨hs, .label (by rw [hp]; exact hL)⟩
    | negative k hB hk =>
      have ha := first_eq_positive_total _ _ _ _ _ hB hr
      have hs : s ≠ k := by intro h; subst s; omega
      exact ⟨hs, .negative k (hp.trans hB) (by rw [first_at, if_neg hs]; exact hk)⟩
    | positive k hD hk =>
      have ha := first_eq_nonpositive_total _ _ _ _ _ hD hr
      have hs : s ≠ k := by intro h; subst s; omega
      exact ⟨hs, .positive k (hp.trans hD) (by rw [first_at, if_neg hs]; exact hk)⟩
  | second x s hs =>
    have hr := heq
    simp only [Face.rank, Face.P, Face.N, second_mass pos x s hs,
      second_mass neg x s hs, second_b x s hs] at hr
    have hr' : rank (x.P-pos (x.at s)+pos (x.P-x.N)-pos x.b+pos (x.b-1))
        (x.N-neg (x.at s)+neg (x.P-x.N)-neg x.b+neg (x.b-1)) (x.P-x.N) = x.rank := hr
    cases hk with
    | label hL =>
      exact False.elim (second_eq_label_forbidden _ _ _ _ hL hr')
    | negative k hB hk =>
      obtain ⟨ha,hb⟩ := second_eq_positive_total _ _ _ _ hB hr'
      have hsk : s ≠ k := by intro h; subst s; omega
      have hjk : x.label ≠ k := by
        intro h
        have he : x.b = x.at k := by unfold Face.b; rw [h]
        omega
      exact ⟨hsk, .negative k (hp.trans hB)
        (by rw [second_at, if_neg hjk, if_neg hsk]; exact hk)⟩
    | positive k hD hk =>
      obtain ⟨ha,hb⟩ := second_eq_nonpositive_total _ _ _ _ hD hr'
      have hsk : s ≠ k := by intro h; subst s; omega
      have hjk : x.label ≠ k := by
        intro h
        have he : x.b = x.at k := by unfold Face.b; rw [h]
        omega
      exact ⟨hsk, .positive k (hp.trans hD)
        (by rw [second_at, if_neg hjk, if_neg hsk]; exact hk)⟩

inductive Trace : List (Fin d) → Face d → Face d → Prop
  | nil (x : Face d) : Trace [] x x
  | cons {s : Fin d} {ss : List (Fin d)} {x y z : Face d}
      (h : Step s x y) (rest : Trace ss y z) : Trace (s::ss) x z

theorem trace_nonincrease {ss : List (Fin d)} {x y : Face d} (h : Trace ss x y) :
    y.rank ≤ x.rank := by
  induction h with
  | nil => exact Int.le_refl _
  | cons h rest ih =>
    exact Int.le_trans ih (step_nonincrease h)

theorem protected_trace {ss : List (Fin d)} {x y : Face d} (h : Trace ss x y)
    (he : y.rank = x.rank) {k : Fin d} (hk : Protected x k) :
    k ∉ ss ∧ Protected y k := by
  induction h with
  | nil => exact ⟨by simp, hk⟩
  | cons h rest ih =>
    have h1 := step_nonincrease h
    have h2 := trace_nonincrease rest
    have he1 : _ = _ := Int.le_antisymm h1 (by omega)
    obtain ⟨hsk,hky⟩ := protected_step h he1 hk
    obtain ⟨hn,hkz⟩ := ih (by omega) hky
    exact ⟨by simp [Ne.symm hsk,hn], hkz⟩

def Complete (ss : List (Fin d)) : Prop := ∀ k : Fin d, k ∈ ss

theorem complete_trace_drop {ss : List (Fin d)} {x y : Face d}
    (h : Trace ss x y) (hc : Complete ss) (hl : x.live) : y.rank < x.rank := by
  have hn := trace_nonincrease h
  by_cases he : y.rank < x.rank
  · exact he
  · obtain ⟨k,hk⟩ := protected_exists x hl
    have havoid := (protected_trace h (by omega) hk).1
    exact False.elim (havoid (hc k))

def Face.zero (x : Face d) : Prop := x.P = 0 ∧ x.N = 0

theorem is_live_or_zero (x : Face d) (h : x.admissible) : x.live ∨ x.zero := by
  have hn := face_mass_nonneg x
  unfold Face.live Face.zero Face.admissible at *
  omega

theorem mass_dominates (f : Int → Int) (hf : ∀ a, 0 ≤ f a)
    (xs : List Int) (a : Int) (ha : a ∈ xs) : f a ≤ mass f xs := by
  induction xs with
  | nil => simp at ha
  | cons b bs ih =>
    simp only [List.mem_cons] at ha
    simp only [mass, List.map_cons, List.sum_cons]
    have hn := mass_nonneg f hf bs
    rcases ha with h | h
    · subst b
      unfold mass at hn
      omega
    · have hb := hf b
      have hh := ih h
      unfold mass at hh
      omega

theorem coordinate_bounds (x : Face d) (k : Fin d) :
    -x.N ≤ x.at k ∧ x.at k ≤ x.P := by
  have hmem : x.at k ∈ x.coord.toList := by
    have hk : k.val < x.coord.toList.length := by simp
    have h := List.getElem_mem (l := x.coord.toList) hk
    rw [Vector.getElem_toList] at h
    exact h
  have hp := mass_dominates pos (fun a => by unfold pos; omega) x.coord.toList _ hmem
  have hn := mass_dominates neg (fun a => by unfold neg; omega) x.coord.toList _ hmem
  change pos (x.at k) ≤ x.P at hp
  change neg (x.at k) ≤ x.N at hn
  unfold pos neg at *
  omega

theorem zero_iff_coordinates (x : Face d) : x.zero ↔ ∀ k, x.at k = 0 := by
  constructor
  · intro h k
    have hb := coordinate_bounds x k
    unfold Face.zero at h
    omega
  · intro h
    have hn := face_mass_nonneg x
    by_cases hp : 0 < x.P
    · obtain ⟨k,hk⟩ := positive_coordinate x hp
      rw [h k] at hk
      omega
    · by_cases hn' : 0 < x.N
      · obtain ⟨k,hk⟩ := negative_coordinate x hn'
        rw [h k] at hk
        omega
      · unfold Face.zero
        omega

theorem zero_step {x y : Face d} {s : Fin d} (h : Step s x y)
    (hz : x.zero) (hy : y.admissible) : y.zero := by
  have hc := (zero_iff_coordinates x).mp hz
  have hb : x.b = 0 := hc x.label
  cases h with
  | first x s =>
    rw [zero_iff_coordinates]
    intro k
    rw [first_at, hc k]
    unfold Face.zero at hz
    split <;> omega
  | second x s hs =>
    have hp : (x.second s).P = 0 := by
      unfold Face.P
      rw [second_mass pos x s hs]
      change x.P-pos (x.at s)+pos (x.P-x.N)-pos x.b+pos (x.b-1) = 0
      rw [hc s,hb]
      unfold Face.zero at hz
      unfold pos
      omega
    have hn : (x.second s).N = 1 := by
      unfold Face.N
      rw [second_mass neg x s hs]
      change x.N-neg (x.at s)+neg (x.P-x.N)-neg x.b+neg (x.b-1) = 1
      rw [hc s,hb]
      unfold Face.zero at hz
      unfold neg
      omega
    unfold Face.admissible at hy
    omega

-- Every literal intermediate face satisfies the necessary slab condition.
inductive ValidTrace : List (Fin d) → Face d → Face d → Prop
  | nil (x : Face d) (hx : x.admissible) : ValidTrace [] x x
  | cons {s : Fin d} {ss : List (Fin d)} {x y z : Face d}
      (hx : x.admissible) (h : Step s x y) (rest : ValidTrace ss y z) :
      ValidTrace (s::ss) x z

theorem valid_start {ss : List (Fin d)} {x y : Face d} (h : ValidTrace ss x y) :
    x.admissible := by cases h <;> assumption

theorem valid_end {ss : List (Fin d)} {x y : Face d} (h : ValidTrace ss x y) :
    y.admissible := by induction h <;> assumption

theorem valid_to_trace {ss : List (Fin d)} {x y : Face d} (h : ValidTrace ss x y) :
    Trace ss x y := by
  induction h with
  | nil => exact .nil _
  | cons hx h _ ih => exact .cons h ih

theorem zero_trace {ss : List (Fin d)} {x y : Face d} (h : ValidTrace ss x y)
    (hz : x.zero) : y.zero := by
  induction h with
  | nil => exact hz
  | cons hx h rest ih =>
    exact ih (zero_step h hz (valid_start rest))

inductive WindowTrace : Nat → Face d → Face d → Prop
  | nil (x : Face d) (hx : x.admissible) : WindowTrace 0 x x
  | cons {ss : List (Fin d)} {n : Nat} {x y z : Face d}
      (h : ValidTrace ss x y) (hc : Complete ss) (rest : WindowTrace n y z) :
      WindowTrace (n+1) x z

theorem zero_windows {n : Nat} {x y : Face d} (h : WindowTrace n x y)
    (hz : x.zero) : y.zero := by
  induction h with
  | nil => exact hz
  | cons h hc rest ih => exact ih (zero_trace h hz)

theorem window_rank_bound {n : Nat} {x y : Face d} (h : WindowTrace n x y) :
    y.zero ∨ ((n : Int) + y.rank ≤ x.rank ∧ 0 ≤ y.rank) := by
  induction h with
  | nil x hx =>
    exact Or.inr ⟨by simp, face_rank_nonneg x hx⟩
  | cons h hc rest ih =>
    rcases ih with hz | ⟨hr,hn⟩
    · exact Or.inl hz
    · rcases is_live_or_zero _ (valid_start h) with hl | hx
      · have hd := complete_trace_drop (valid_to_trace h) hc hl
        exact Or.inr ⟨by omega,hn⟩
      · exact Or.inl (zero_windows rest (zero_trace h hx))

theorem enough_windows_zero {n : Nat} {x y : Face d} (h : WindowTrace n x y)
    (hn : x.rank < (n : Int)) : ∀ k, y.at k = 0 := by
  rcases window_rank_bound h with hz | ⟨hr,hy⟩
  · exact (zero_iff_coordinates y).mp hz
  · omega

-- Positive integer rows suffice for the discrete planes M^t 1.
def sumFin (f : Fin d → Int) : Int := (List.ofFn f).sum

theorem sumFin_add (f g : Fin d → Int) :
    sumFin (fun k => f k + g k) = sumFin f + sumFin g := by
  induction d with
  | zero => simp [sumFin]
  | succ d ih =>
    simp only [sumFin, List.ofFn_succ, List.sum_cons]
    have h := ih (fun k => f k.succ) (fun k => g k.succ)
    unfold sumFin at h
    omega

theorem sumFin_const_mul (c : Int) (f : Fin d → Int) :
    sumFin (fun k => c * f k) = c * sumFin f := by
  induction d with
  | zero => simp [sumFin]
  | succ d ih =>
    simp only [sumFin, List.ofFn_succ, List.sum_cons, Int.mul_add]
    have h := ih (fun k => f k.succ)
    unfold sumFin at h
    rw [h]

theorem sumFin_zero : sumFin (fun _ : Fin d => 0) = 0 := by
  induction d with
  | zero => simp [sumFin]
  | succ d ih => simpa [sumFin, List.ofFn_succ] using ih

theorem sumFin_single (s : Fin d) (a : Int) :
    sumFin (fun k => if k=s then a else 0) = a := by
  induction d with
  | zero => exact Fin.elim0 s
  | succ d ih =>
    simp only [sumFin, List.ofFn_succ, List.sum_cons]
    refine Fin.cases ?_ (fun j => ?_) s
    · simp [Fin.succ_ne_zero]
      have hzero := sumFin_zero (d := d)
      unfold sumFin at hzero
      omega
    · have hne : (0 : Fin (d+1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      simp [hne]
      exact ih j

theorem sumFin_nonneg (f : Fin d → Int) (h : ∀ k, 0 ≤ f k) : 0 ≤ sumFin f := by
  induction d with
  | zero => simp [sumFin]
  | succ d ih =>
    simp only [sumFin, List.ofFn_succ, List.sum_cons]
    have hn := ih (fun k => f k.succ) (fun k => h k.succ)
    unfold sumFin at hn
    have h0 := h 0
    omega

theorem sumFin_dominates (f : Fin d → Int) (h : ∀ k, 0 ≤ f k) (s : Fin d) :
    f s ≤ sumFin f := by
  let g : Fin d → Int := fun k => if k=s then 0 else f k
  have hg : ∀ k, 0 ≤ g k := by intro k; unfold g; split <;> simp [h]
  have he : f = (fun k => g k + if k=s then f s else 0) := by
    funext k
    unfold g
    by_cases hk : k=s
    · subst k; simp
    · simp [hk]
  have hn := sumFin_nonneg g hg
  have hh := congrArg sumFin he
  rw [sumFin_add, sumFin_single] at hh
  omega

theorem sumFin_coords (x : Face d) : sumFin x.at = x.P-x.N := by
  have he : List.ofFn x.at = x.coord.toList := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      rw [List.getElem_ofFn, Vector.getElem_toList]
      rfl
  unfold sumFin Face.P Face.N
  rw [he, sum_signed]

abbrev Row (d : Nat) := Fin d → Int
def Row.positive (u : Row d) : Prop := ∀ k, 0 < u k
def dot (u : Row d) (x : Face d) := sumFin (fun k => u k * x.at k)
def slab (u : Row d) (x : Face d) : Prop := 0 ≤ dot u x ∧ dot u x < u x.label
def nextRow (s : Fin d) (u : Row d) : Row d :=
  fun k => if k=s then u k else u k+u s

theorem nextRow_positive (u : Row d) (s : Fin d) (hu : Row.positive u) :
    Row.positive (nextRow s u) := by
  intro k
  have hk := hu k
  have hs := hu s
  unfold nextRow
  split <;> omega

theorem slab_admissible (u : Row d) (x : Face d)
    (hu : Row.positive u) (hx : slab u x) : x.admissible := by
  have hm := face_mass_nonneg x
  by_cases hp : x.P = 0
  · have hn : x.N = 0 := by
      by_cases hn : x.N = 0
      · exact hn
      · obtain ⟨k,hk⟩ := negative_coordinate x (by omega)
        let f : Fin d → Int := fun i => u i * (-x.at i)
        have hf : ∀ i, 0 ≤ f i := by
          intro i
          have hb := (coordinate_bounds x i).2
          exact Int.mul_nonneg (Int.le_of_lt (hu i)) (by omega)
        have hpos : 0 < f k := Int.mul_pos (hu k) (by omega)
        have hdom := sumFin_dominates f hf k
        have he : dot u x + sumFin f = 0 := by
          unfold dot
          rw [← sumFin_add]
          have hzero : (fun i => u i * x.at i + f i) = (fun _ : Fin d => 0) := by
            funext i
            simp [f, Int.mul_neg]; omega
          rw [hzero]
          exact sumFin_zero
        unfold slab at hx
        omega
    have hb := (coordinate_bounds x x.label)
    unfold Face.admissible Face.b
    exact Or.inr ⟨hn, by omega⟩
  · by_cases hn : x.N = 0
    · have hb : 0 ≤ x.b := by
        have h := (coordinate_bounds x x.label).1
        unfold Face.b
        omega
      have hdom := sumFin_dominates (fun k => u k * x.at k)
        (fun k => Int.mul_nonneg (Int.le_of_lt (hu k)) (by
          have hb := (coordinate_bounds x k).1
          omega)) x.label
      have hlabel : x.b = 0 := by
        by_cases h0 : x.b = 0
        · exact h0
        · have hmul := Int.mul_le_mul_of_nonneg_left (show 1 ≤ x.b by omega)
            (Int.le_of_lt (hu x.label))
          have he : u x.label * x.b ≤ dot u x := hdom
          rw [Int.mul_one] at hmul
          unfold slab at hx
          omega
      exact Or.inr ⟨hn,hlabel⟩
    · exact Or.inl ⟨by omega,by omega⟩

theorem dot_first (u : Row d) (x : Face d) (s : Fin d) :
    dot u (x.first s) = dot (nextRow s u) x := by
  let g : Fin d → Int := fun k => u k * x.at k
  let t : Int := u s * x.at s
  let r : Int := u s * (x.P-x.N)
  have ha : (fun k => u k * (x.first s).at k) =
      (fun k => g k + if k=s then r-t else 0) := by
    funext k
    rw [first_at]
    by_cases hk : k=s
    · subst k
      simp [g,t,r]; omega
    · simp [hk,Ne.symm hk,g]
  have hb : (fun k => nextRow s u k * x.at k) =
      (fun k => (g k + u s * x.at k) + if k=s then -t else 0) := by
    funext k
    by_cases hk : k=s
    · subst k
      simp [nextRow,g,t]; omega
    · simp [nextRow,hk,g,Int.add_mul]
  unfold dot
  rw [ha,hb,sumFin_add,sumFin_single,sumFin_add,sumFin_single,sumFin_add,
    sumFin_const_mul,sumFin_coords]
  change sumFin g + (r-t) = sumFin g + r + -t
  omega

theorem dot_second (u : Row d) (x : Face d) (s : Fin d) (hs : s ≠ x.label) :
    dot u (x.second s) = dot (nextRow s u) x - u x.label := by
  have he : (fun k => u k * (x.second s).at k) =
      (fun k => u k * (x.first s).at k + if k=x.label then -u x.label else 0) := by
    funext k
    rw [first_at, second_at]
    by_cases hk : k=x.label
    · subst k
      simp [hs,Int.mul_sub,Face.b]; omega
    · simp [hk,Ne.symm hk]
  unfold dot
  rw [he,sumFin_add,sumFin_single]
  change dot u (x.first s) + -u x.label = _
  rw [dot_first]
  unfold dot
  omega

def select (s : Fin d) (u : Row d) (x : Face d) : Face d :=
  if s ≠ x.label ∧ u x.label ≤ dot (nextRow s u) x
  then x.second s else x.first s

theorem select_step (s : Fin d) (u : Row d) (x : Face d) :
    Step s x (select s u x) := by
  unfold select
  split
  · rename_i h
    exact .second x s h.1
  · exact .first x s

theorem select_slab (s : Fin d) (u : Row d) (x : Face d)
    (hx : slab (nextRow s u) x) :
    slab u (select s u x) := by
  unfold select
  by_cases hj : s=x.label
  · rw [if_neg (by simp [hj])]
    unfold slab at *
    rw [dot_first]
    change 0 ≤ dot (nextRow s u) x ∧ dot (nextRow s u) x < u x.label
    have he : nextRow s u x.label = u x.label := by simp [nextRow,hj]
    change 0 ≤ dot (nextRow s u) x ∧ dot (nextRow s u) x < nextRow s u x.label at hx
    simpa [he] using hx
  · have he : nextRow s u x.label = u x.label+u s := by simp [nextRow,Ne.symm hj]
    by_cases hh : u x.label ≤ dot (nextRow s u) x
    · rw [if_pos ⟨hj,hh⟩]
      unfold slab at *
      rw [dot_second u x s hj]
      change 0 ≤ dot (nextRow s u) x - u x.label ∧
        dot (nextRow s u) x - u x.label < u s
      rw [he] at hx
      omega
    · rw [if_neg (by simp [hh])]
      unfold slab at *
      rw [dot_first]
      change 0 ≤ dot (nextRow s u) x ∧ dot (nextRow s u) x < u x.label
      omega

def advance (u : Row d) (ss : List (Fin d)) : Row d :=
  ss.foldl (fun v s => nextRow s v) u

-- The directive is in forward order; unique ancestor selection is in reverse.
def descend (u : Row d) (ss : List (Fin d)) (x : Face d) : Face d :=
  match ss with
  | [] => x
  | s::rest => select s u (descend (nextRow s u) rest x)

theorem advance_positive (u : Row d) (ss : List (Fin d)) (hu : Row.positive u) :
    Row.positive (advance u ss) := by
  induction ss generalizing u with
  | nil => exact hu
  | cons s ss ih => exact ih (nextRow s u) (nextRow_positive u s hu)

theorem descend_slab (u : Row d) (ss : List (Fin d)) (x : Face d)
    (hx : slab (advance u ss) x) : slab u (descend u ss x) := by
  induction ss generalizing u with
  | nil => exact hx
  | cons s ss ih =>
    exact select_slab s u _ (ih (nextRow s u) hx)

theorem valid_append {as bs : List (Fin d)} {x y z : Face d}
    (h : ValidTrace as x y) (h' : ValidTrace bs y z) : ValidTrace (as++bs) x z := by
  induction h with
  | nil => exact h'
  | cons hx h rest ih => exact .cons hx h (ih h')

theorem descend_valid (u : Row d) (ss : List (Fin d)) (x : Face d)
    (hu : Row.positive u) (hx : slab (advance u ss) x) :
    ValidTrace ss.reverse x (descend u ss x) := by
  induction ss generalizing u with
  | nil => exact .nil x (slab_admissible u x hu hx)
  | cons s ss ih =>
    have htail := ih (nextRow s u) (nextRow_positive u s hu) hx
    have hh := descend_slab (nextRow s u) ss x hx
    have h1 := select_step s u (descend (nextRow s u) ss x)
    have h2 := select_slab s u _ hh
    have hsingle : ValidTrace [s] (descend (nextRow s u) ss x)
        (select s u (descend (nextRow s u) ss x)) :=
      .cons (slab_admissible _ _ (nextRow_positive u s hu) hh) h1
        (.nil _ (slab_admissible u _ hu h2))
    simpa [descend, List.reverse_cons] using valid_append htail hsingle

def advanceBlocks (u : Row d) (ws : List (List (Fin d))) : Row d :=
  ws.foldl advance u

def descendBlocks (u : Row d) (ws : List (List (Fin d))) (x : Face d) : Face d :=
  match ws with
  | [] => x
  | w::rest => descend u w (descendBlocks (advance u w) rest x)

theorem advanceBlocks_positive (u : Row d) (ws : List (List (Fin d))) (hu : Row.positive u) :
    Row.positive (advanceBlocks u ws) := by
  induction ws generalizing u with
  | nil => exact hu
  | cons w ws ih => exact ih _ (advance_positive u w hu)

theorem descendBlocks_slab (u : Row d) (ws : List (List (Fin d))) (x : Face d)
    (hx : slab (advanceBlocks u ws) x) : slab u (descendBlocks u ws x) := by
  induction ws generalizing u with
  | nil => exact hx
  | cons w ws ih => exact descend_slab u w _ (ih (advance u w) hx)

theorem window_append {n m : Nat} {x y z : Face d}
    (h : WindowTrace n x y) (h' : WindowTrace m y z) : WindowTrace (n+m) x z := by
  induction h with
  | nil => simpa using h'
  | cons h hc rest ih =>
    have he := WindowTrace.cons h hc (ih h')
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using he

theorem descendBlocks_trace (u : Row d) (ws : List (List (Fin d))) (x : Face d)
    (hu : Row.positive u) (hx : slab (advanceBlocks u ws) x)
    (hc : ∀ w ∈ ws, Complete w) : WindowTrace ws.length x (descendBlocks u ws x) := by
  induction ws generalizing u with
  | nil => exact .nil x (slab_admissible u x hu hx)
  | cons w ws ih =>
    have htail := ih (advance u w) (advance_positive u w hu) hx (fun t ht => hc t (by simp [ht]))
    have hh := descendBlocks_slab (advance u w) ws x hx
    have hw := descend_valid u w _ hu hh
    have hcomplete : Complete w.reverse := by
      intro k
      simpa using hc w (by simp) k
    have honce : WindowTrace 1 (descendBlocks (advance u w) ws x)
        (descendBlocks u (w::ws) x) :=
      .cons hw hcomplete (.nil _ (slab_admissible u _ hu (descend_slab u w _ hh)))
    exact window_append htail honce

theorem mass_upper (f : Int → Int) (xs : List Int) (K : Int)
    (h : ∀ a ∈ xs, f a ≤ K) : mass f xs ≤ (xs.length : Int)*K := by
  induction xs with
  | nil => simp [mass]
  | cons a as ih =>
    have ha := h a (by simp)
    have hs := ih (fun b hb => h b (by simp [hb]))
    simp only [mass, List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ, Int.add_mul]
    unfold mass at hs
    rw [Int.one_mul]
    omega

theorem cube_rank_bound (x : Face d) (K : Int) (hK : 0 ≤ K)
    (hx : ∀ k, -K ≤ x.at k ∧ x.at k ≤ K) : x.rank ≤ 4*(d : Int)*K+3 := by
  have hp : x.P ≤ (d : Int)*K := by
    unfold Face.P
    have h := mass_upper pos x.coord.toList K (fun a ha => by
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ha
      rw [Vector.getElem_toList] at he
      have hi' : i < d := by simpa using hi
      have hb := hx ⟨i,hi'⟩
      change -K ≤ x.coord[i] ∧ x.coord[i] ≤ K at hb
      rw [he] at hb
      unfold pos
      omega)
    simpa using h
  have hn : x.N ≤ (d : Int)*K := by
    unfold Face.N
    have h := mass_upper neg x.coord.toList K (fun a ha => by
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ha
      rw [Vector.getElem_toList] at he
      have hi' : i < d := by simpa using hi
      have hb := hx ⟨i,hi'⟩
      change -K ≤ x.coord[i] ∧ x.coord[i] ≤ K at hb
      rw [he] at hb
      unfold neg
      omega)
    simpa using h
  unfold Face.rank rank
  rw [Int.mul_assoc]
  omega

-- The finite prefix theorem, with an arbitrary trailing partial window.
theorem cube_covered {u : Row d} {ws : List (List (Fin d))} {tail : List (Fin d)}
    {x : Face d} {K : Int}
    (hu : Row.positive u) (hc : ∀ w ∈ ws, Complete w)
    (hx : slab (advance (advanceBlocks u ws) tail) x)
    (hK : 0 ≤ K) (hbox : ∀ k, -K ≤ x.at k ∧ x.at k ≤ K)
    (hcount : 4*(d : Int)*K+3 < (ws.length : Int)) :
    ∀ k, (descendBlocks u ws (descend (advanceBlocks u ws) tail x)).at k = 0 := by
  have ht := descend_valid (advanceBlocks u ws) tail x (advanceBlocks_positive u ws hu) hx
  have hmono := trace_nonincrease (valid_to_trace ht)
  have hbound := cube_rank_bound x K hK hbox
  have hw := descendBlocks_trace u ws _ hu (descend_slab (advanceBlocks u ws) tail x hx) hc
  exact enough_windows_zero hw (by omega)

theorem advance_append (u : Row d) (as bs : List (Fin d)) :
    advance u (as++bs) = advance (advance u as) bs := by
  exact List.foldl_append

theorem descend_append (u : Row d) (as bs : List (Fin d)) (x : Face d) :
    descend u (as++bs) x = descend u as (descend (advance u as) bs x) := by
  induction as generalizing u with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append,descend,advance,List.foldl_cons]
    exact congrArg (select a u) (ih (nextRow a u))

theorem advanceBlocks_flat (u : Row d) (ws : List (List (Fin d))) :
    advanceBlocks u ws = advance u ws.flatten := by
  induction ws generalizing u with
  | nil => rfl
  | cons w ws ih =>
    change advanceBlocks (advance u w) ws = advance u (w++ws.flatten)
    rw [advance_append,ih]

theorem descendBlocks_flat (u : Row d) (ws : List (List (Fin d))) (x : Face d) :
    descendBlocks u ws x = descend u ws.flatten x := by
  induction ws generalizing u with
  | nil => rfl
  | cons w ws ih =>
    change descend u w (descendBlocks (advance u w) ws x) = descend u (w++ws.flatten) x
    rw [descend_append,ih]

theorem complete_prefix_cube {u : Row d} {ws : List (List (Fin d))} {tail : List (Fin d)}
    {x : Face d} {K : Int}
    (hu : Row.positive u) (hc : ∀ w ∈ ws, Complete w)
    (hx : slab (advance u (ws.flatten++tail)) x)
    (hK : 0 ≤ K) (hbox : ∀ k, -K ≤ x.at k ∧ x.at k ≤ K)
    (hcount : 4*(d : Int)*K+3 < (ws.length : Int)) :
    ∀ k, (descend u (ws.flatten++tail) x).at k = 0 := by
  rw [advance_append, ← advanceBlocks_flat] at hx
  rw [descend_append, ← advanceBlocks_flat, ← descendBlocks_flat]
  exact cube_covered hu hc hx hK hbox hcount

end SAdicARRank

#print axioms SAdicARRank.sum_signed
#print axioms SAdicARRank.vector_mass_set
#print axioms SAdicARRank.first_other
#print axioms SAdicARRank.first_label
#print axioms SAdicARRank.second_child
#print axioms SAdicARRank.phase_eq_of_rank_eq
#print axioms SAdicARRank.step_nonincrease
#print axioms SAdicARRank.protected_exists
#print axioms SAdicARRank.protected_step
#print axioms SAdicARRank.complete_trace_drop
#print axioms SAdicARRank.zero_iff_coordinates
#print axioms SAdicARRank.zero_step
#print axioms SAdicARRank.enough_windows_zero
#print axioms SAdicARRank.slab_admissible
#print axioms SAdicARRank.dot_first
#print axioms SAdicARRank.dot_second
#print axioms SAdicARRank.select_step
#print axioms SAdicARRank.select_slab
#print axioms SAdicARRank.descend_valid
#print axioms SAdicARRank.descendBlocks_trace
#print axioms SAdicARRank.cube_rank_bound
#print axioms SAdicARRank.complete_prefix_cube

namespace SAdicARRank

/-! Literal word/Parikh binding. A selected elementary branch is an actual
occurrence, and recursive descent yields an ordered composite prefix. -/

def unit (j : Fin d) (k : Fin d) : Int := if k=j then 1 else 0

def parikh : List (Fin d) → Fin d → Int
  | [], _ => 0
  | a::as, k => unit a k + parikh as k

def arImage (s j : Fin d) : List (Fin d) := if j=s then [j] else [j,s]
def expand (s : Fin d) (p : List (Fin d)) : List (Fin d) := p.flatMap (arImage s)

def act (s : Fin d) (v : Fin d → Int) (k : Fin d) : Int :=
  if k=s then sumFin v else v k

def image (w : List (Fin d)) (j : Fin d) : List (Fin d) :=
  match w with
  | [] => [j]
  | s::ss => expand s (image ss j)

def actWord (w : List (Fin d)) (v : Fin d → Int) : Fin d → Int :=
  match w with
  | [] => v
  | s::ss => act s (actWord ss v)

theorem parikh_append (p q : List (Fin d)) (k : Fin d) :
    parikh (p++q) k = parikh p k + parikh q k := by
  induction p with
  | nil => simp [parikh]
  | cons a p ih => simp [parikh,ih]; omega

theorem sumFin_neg (v : Fin d → Int) : sumFin (fun k => -v k) = -sumFin v := by
  have h := sumFin_const_mul (-1) v
  simp [Int.neg_mul,Int.one_mul] at h
  exact h

theorem sumFin_sub (v w : Fin d → Int) :
    sumFin (fun k => v k-w k) = sumFin v-sumFin w := by
  simp [Int.sub_eq_add_neg,sumFin_add,sumFin_neg]

theorem act_add (s : Fin d) (v w : Fin d → Int) (k : Fin d) :
    act s (fun i => v i+w i) k = act s v k+act s w k := by
  by_cases hk : k=s <;> simp [act,hk,sumFin_add]

theorem act_sub (s : Fin d) (v w : Fin d → Int) (k : Fin d) :
    act s (fun i => v i-w i) k = act s v k-act s w k := by
  by_cases hk : k=s <;> simp [act,hk,sumFin_sub]

theorem act_unit (s j k : Fin d) : act s (unit j) k = parikh (arImage s j) k := by
  have hsum : sumFin (unit j) = 1 := sumFin_single j 1
  by_cases hjs : j=s
  · subst j
    by_cases hk : k=s <;> simp [act,arImage,parikh,unit,hk,hsum]
  · by_cases hk : k=s
    · subst k
      simp [act,arImage,parikh,unit,hjs,Ne.symm hjs,hsum]
    · simp [act,arImage,parikh,unit,hjs,hk]

theorem act_parikh (s : Fin d) (p : List (Fin d)) (k : Fin d) :
    act s (parikh p) k = parikh (expand s p) k := by
  induction p with
  | nil =>
    by_cases hk : k=s <;> simp [act,parikh,expand,hk,sumFin_zero]
  | cons a p ih =>
    change act s (fun i => unit a i+parikh p i) k = _
    rw [act_add,act_unit,ih]
    simp only [expand,List.flatMap_cons,parikh_append]

theorem first_action (s : Fin d) (x : Face d) (k : Fin d) :
    (x.first s).at k = act s x.at k := by
  rw [first_at]
  by_cases hk : k=s
  · subst k
    simp [act,sumFin_coords]
  · simp [act,hk,Ne.symm hk]

theorem step_occurrence {s : Fin d} {x y : Face d} (h : Step s x y) :
    ∃ p q, arImage s x.label = p ++ y.label :: q ∧
      ∀ k, y.at k = act s x.at k-parikh p k := by
  cases h with
  | first x s =>
    by_cases hj : x.label=s
    · exact ⟨[],[],by simp [arImage,hj,Face.first],fun k => by simp [parikh,first_action]⟩
    · exact ⟨[],[s],by simp [arImage,hj,Face.first],fun k => by simp [parikh,first_action]⟩
  | second x s hs =>
    refine ⟨[x.label],[],by simp [arImage,Ne.symm hs,Face.second],?_⟩
    intro k
    have hf := first_action s x k
    rw [second_at]
    by_cases hj : x.label=k
    · subst k
      simp [parikh,unit,Face.b]
      rw [← hf,first_at,if_neg hs]
    · rw [if_neg hj]
      simp [parikh,unit,Ne.symm hj,first_at] at hf ⊢
      exact hf

theorem literal_descent (u : Row d) (w : List (Fin d)) (x : Face d) :
    ∃ p q, image w x.label = p ++ (descend u w x).label :: q ∧
      ∀ k, (descend u w x).at k = actWord w x.at k-parikh p k := by
  induction w generalizing u with
  | nil => exact ⟨[],[],rfl,fun k => by simp [descend,actWord,parikh]⟩
  | cons s w ih =>
    let a := descend (nextRow s u) w x
    obtain ⟨p,q,hpq,hcoord⟩ := ih (nextRow s u)
    change image w x.label = p ++ a.label :: q at hpq
    change ∀ k, a.at k = actWord w x.at k-parikh p k at hcoord
    obtain ⟨r,t,hrt,hs⟩ := step_occurrence (select_step s u a)
    refine ⟨expand s p ++ r, t ++ expand s q, ?_,?_⟩
    · change expand s (image w x.label) = _
      rw [hpq]
      simp only [expand,List.flatMap_append,List.flatMap_cons]
      rw [hrt]
      simp [descend,a,List.append_assoc]
    · intro k
      change (select s u a).at k = act s (actWord w x.at) k-parikh (expand s p ++ r) k
      rw [hs,parikh_append, ← act_parikh]
      have hfun : a.at = fun i => actWord w x.at i-parikh p i := funext hcoord
      rw [hfun,act_sub]
      omega

/-- Every upper face in the cube is a literal descendant of an origin
    label; the prefix witness is in the actual composed image. -/
theorem literal_origin_cover {u : Row d} {ws : List (List (Fin d))} {tail : List (Fin d)}
    {x : Face d} {K : Int}
    (hu : Row.positive u) (hc : ∀ w ∈ ws, Complete w)
    (hx : slab (advance u (ws.flatten++tail)) x)
    (hK : 0 ≤ K) (hbox : ∀ k, -K ≤ x.at k ∧ x.at k ≤ K)
    (hcount : 4*(d : Int)*K+3 < (ws.length : Int)) :
    ∃ i p q, image (ws.flatten++tail) x.label = p ++ i :: q ∧
      ∀ k, actWord (ws.flatten++tail) x.at k = parikh p k := by
  have hz := complete_prefix_cube hu hc hx hK hbox hcount
  obtain ⟨p,q,hw,hv⟩ := literal_descent u (ws.flatten++tail) x
  refine ⟨(descend u (ws.flatten++tail) x).label,p,q,hw,?_⟩
  intro k
  have hh := hv k
  rw [hz k] at hh
  omega

end SAdicARRank

#print axioms SAdicARRank.act_parikh
#print axioms SAdicARRank.step_occurrence
#print axioms SAdicARRank.literal_descent
#print axioms SAdicARRank.literal_origin_cover

namespace SAdicARRank

/-! The finite bound turns into an eventual prefix theorem whenever each
    alphabet letter occurs arbitrarily late. No gap bound is assumed. -/

def window (σ : Nat → Fin d) (start len : Nat) : List (Fin d) :=
  (List.range len).map (fun k => σ (start+k))

def Reappears (σ : Nat → Fin d) : Prop :=
  ∀ k : Fin d, ∀ start : Nat, ∃ m : Nat, start ≤ m ∧ σ m = k

theorem finite_witness_bound {p : Fin d → Nat → Prop}
    (h : ∀ k, ∃ m, p k m) : ∃ L, ∀ k, ∃ m, m < L ∧ p k m := by
  induction d with
  | zero => exact ⟨0, fun k => Fin.elim0 k⟩
  | succ d ih =>
    obtain ⟨m0, hm0⟩ := h 0
    obtain ⟨L,hL⟩ := ih (p := fun k m => p k.succ m) (fun k => h k.succ)
    refine ⟨max (m0+1) L, fun k => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) k
    · exact ⟨m0, by omega, hm0⟩
    · obtain ⟨m,hm,hp⟩ := hL j
      exact ⟨m, by omega, hp⟩

theorem complete_window_exists (σ : Nat → Fin d) (h : Reappears σ) (start : Nat) :
    ∃ len, Complete (window σ start len) := by
  have hw : ∀ k, ∃ m, start ≤ m ∧ σ m = k := fun k => h k start
  obtain ⟨L,hL⟩ := finite_witness_bound hw
  refine ⟨L, fun k => ?_⟩
  obtain ⟨m,hm,hstart,he⟩ := hL k
  unfold window
  apply List.mem_map.mpr
  refine ⟨m-start, List.mem_range.mpr (by omega), ?_⟩
  rw [Nat.add_sub_of_le hstart,he]

theorem window_append_literal (σ : Nat → Fin d) (start a b : Nat) :
    window σ start (a+b) = window σ start a ++ window σ (start+a) b := by
  unfold window
  rw [List.range_add,List.map_append,List.map_map]
  simp [Function.comp_def,Nat.add_assoc]

theorem complete_windows_exist (σ : Nat → Fin d) (h : Reappears σ)
    (count start : Nat) :
    ∃ ws : List (List (Fin d)), ∃ len : Nat,
      ws.length = count ∧ (∀ w ∈ ws, Complete w) ∧ ws.flatten = window σ start len := by
  induction count generalizing start with
  | zero => exact ⟨[],0,rfl,by simp,by simp [window]⟩
  | succ count ih =>
    obtain ⟨a,ha⟩ := complete_window_exists σ h start
    obtain ⟨ws,b,hcount,hws,hflat⟩ := ih (start+a)
    refine ⟨window σ start a :: ws,a+b,by simp [hcount],?_,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with he | he
      · rw [he]; exact ha
      · exact hws w he
    · simp only [List.flatten_cons,hflat,window_append_literal]

/-- Eventual full origin coverage, including prefixes which end inside an
    arbitrarily long incomplete window. No upper bound on the gaps or
    dimension and no balance or recurrence of the directive are assumed. -/
theorem eventual_origin_cover (σ : Nat → Fin d) (h : Reappears σ)
    (u : Row d) (hu : Row.positive u) (K : Int) (hK : 0 ≤ K) :
    ∃ cutoff : Nat, ∀ n ≥ cutoff, ∀ x : Face d,
      slab (advance u (window σ 0 n)) x →
      (∀ k, -K ≤ x.at k ∧ x.at k ≤ K) →
      ∃ i p q, image (window σ 0 n) x.label = p ++ i :: q ∧
        ∀ k, actWord (window σ 0 n) x.at k = parikh p k := by
  let count := (4*(d : Int)*K+4).toNat
  have hc : 4*(d : Int)*K+3 < (count : Int) := by
    unfold count
    rw [Int.toNat_of_nonneg (by
      have hm := Int.mul_nonneg (show 0 ≤ (d : Int) by omega) hK
      rw [Int.mul_assoc]
      omega)]
    omega
  obtain ⟨ws,len,hcount,hws,hflat⟩ := complete_windows_exist σ h count 0
  refine ⟨len,fun n hn x hs hb => ?_⟩
  let tail := window σ len (n-len)
  have hword : window σ 0 n = ws.flatten ++ tail := by
    rw [hflat]
    have hh := window_append_literal σ 0 len (n-len)
    simpa [Nat.add_sub_of_le hn,tail] using hh
  rw [hword] at hs ⊢
  exact literal_origin_cover hu hws hs hK hb (by omega)

end SAdicARRank

#print axioms SAdicARRank.complete_windows_exist
#print axioms SAdicARRank.eventual_origin_cover

namespace SAdicARRank

/-- The columns of the recursively composed action are the Parikh vectors
    of the actual composed words. -/
theorem actWord_unit (w : List (Fin d)) (j k : Fin d) :
    actWord w (unit j) k = parikh (image w j) k := by
  induction w generalizing k with
  | nil => simp [actWord,image,parikh]
  | cons s w ih =>
    change act s (actWord w (unit j)) k = parikh (expand s (image w j)) k
    rw [show actWord w (unit j) = parikh (image w j) from funext ih]
    exact act_parikh s (image w j) k


theorem parikh_total (p : List (Fin d)) :
    sumFin (parikh p) = (p.length : Int) := by
  induction p with
  | nil => exact sumFin_zero
  | cons j p ih =>
    change sumFin (fun k => unit j k + parikh p k) = ((p.length+1 : Nat) : Int)
    rw [sumFin_add,show sumFin (unit j) = 1 from sumFin_single j 1,ih]
    omega

def pairing (u v : Fin d → Int) := sumFin (fun k => u k * v k)

theorem pairing_act (u v : Fin d → Int) (s : Fin d) :
    pairing u (act s v) = pairing (nextRow s u) v := by
  let x : Face d := ⟨Vector.ofFn v,s⟩
  have hv : x.at = v := by
    funext k
    simp [x,Face.at]
  have hfirst : (x.first s).at = act s v := by
    rw [← hv]
    exact funext (first_action s x)
  have he := dot_first u x s
  change pairing u (x.first s).at = pairing (nextRow s u) x.at at he
  rwa [hfirst,hv] at he

theorem pairing_actWord (u v : Fin d → Int) (w : List (Fin d)) :
    pairing u (actWord w v) = pairing (advance u w) v := by
  induction w generalizing u with
  | nil => rfl
  | cons s w ih =>
    change pairing u (act s (actWord w v)) = pairing (advance (nextRow s u) w) v
    rw [pairing_act,ih]

theorem pairing_unit (u : Row d) (j : Fin d) :
    pairing u (unit j) = u j := by
  unfold pairing
  have h : (fun k => u k * unit j k) = fun k => if k=j then u j else 0 := by
    funext k
    by_cases hk : k=j <;> simp [unit,hk]
  rw [h,sumFin_single]

/-- In the base row of ones the upper slab widths are the literal
    image lengths. This is precisely the integer row M^t 1. -/
theorem row_image_length (w : List (Fin d)) (j : Fin d) :
    advance (fun _ => 1) w j = ((image w j).length : Int) := by
  have h := pairing_actWord (fun _ : Fin d => 1) (unit j) w
  rw [pairing_unit] at h
  have he : actWord w (unit j) = parikh (image w j) := funext (actWord_unit w j)
  rw [he] at h
  unfold pairing at h
  simp only [Int.one_mul,parikh_total] at h
  exact h.symm

end SAdicARRank

#print axioms SAdicARRank.actWord_unit
#print axioms SAdicARRank.pairing_actWord
#print axioms SAdicARRank.row_image_length

namespace SAdicARRank

/-- The elementary Brun substitution (0,12,2) is outside the rank's
    scope: its fixed-label literal child increases the rank on a slab. -/
theorem brun_rank_control :
    let y : Face 3 := ⟨#v[-2,1,0],0⟩
    let x : Face 3 := ⟨y.coord.set 2 (y.at 2 + y.at 1) (by decide),y.label⟩
    slab (fun k => if k=1 then 2 else 1) y ∧ slab (fun _ => 1) x ∧
      y.rank = 4 ∧ x.rank = 8 := by
  dsimp only
  unfold slab
  decide

end SAdicARRank

#print axioms SAdicARRank.brun_rank_control

namespace SAdicARRank

/-! The elementary action is invertible over the integers. This supplies
the actual inverse-matrix form of dual-origin membership without importing
a matrix inverse or a determinant theorem. -/

def unact (s : Fin d) (v : Fin d → Int) (k : Fin d) : Int :=
  if k=s then 2*v s-sumFin v else v k

theorem sumFin_act (s : Fin d) (v : Fin d → Int) :
    sumFin (act s v) = 2*sumFin v - v s := by
  have h : act s v = fun k => v k + if k=s then sumFin v-v s else 0 := by
    funext k
    by_cases hk : k=s
    · subst k
      simp [act]; omega
    · simp [act,hk]
  rw [h,sumFin_add,sumFin_single]
  omega

theorem sumFin_unact (s : Fin d) (v : Fin d → Int) :
    sumFin (unact s v) = v s := by
  have h : unact s v = fun k => v k + if k=s then v s-sumFin v else 0 := by
    funext k
    by_cases hk : k=s
    · subst k
      simp [unact]; omega
    · simp [unact,hk]
  rw [h,sumFin_add,sumFin_single]
  omega

theorem unact_act (s : Fin d) (v : Fin d → Int) : unact s (act s v) = v := by
  funext k
  by_cases hk : k=s
  · subst k
    simp [unact,act,sumFin_act]
    omega
  · simp [unact,act,hk]

theorem act_unact (s : Fin d) (v : Fin d → Int) : act s (unact s v) = v := by
  funext k
  by_cases hk : k=s
  · subst k
    simp [act,sumFin_unact]
  · simp [act,unact,hk]

def unactWord (w : List (Fin d)) (v : Fin d → Int) : Fin d → Int :=
  match w with
  | [] => v
  | s::ss => unactWord ss (unact s v)

theorem unactWord_actWord (w : List (Fin d)) (v : Fin d → Int) :
    unactWord w (actWord w v) = v := by
  induction w generalizing v with
  | nil => rfl
  | cons s w ih => simp [unactWord,actWord,unact_act,ih]

theorem actWord_unactWord (w : List (Fin d)) (v : Fin d → Int) :
    actWord w (unactWord w v) = v := by
  induction w generalizing v with
  | nil => rfl
  | cons s w ih => simp [unactWord,actWord,ih,act_unact]

/-- The literal dual image of the union of origin faces: the prefix
    belongs to the actual composed word and its inverse incidence
    column is exactly the upper coordinate. -/
def DualOrigin (w : List (Fin d)) (x : Face d) : Prop :=
  ∃ i p q, image w x.label = p ++ i :: q ∧ x.at = unactWord w (parikh p)

theorem eventual_dual_origin_cover (σ : Nat → Fin d) (h : Reappears σ)
    (K : Int) (hK : 0 ≤ K) :
    ∃ cutoff : Nat, ∀ n ≥ cutoff, ∀ x : Face d,
      slab (advance (fun _ => 1) (window σ 0 n)) x →
      (∀ k, -K ≤ x.at k ∧ x.at k ≤ K) →
      DualOrigin (window σ 0 n) x := by
  obtain ⟨cutoff,hcover⟩ := eventual_origin_cover σ h (fun _ => 1)
    (fun _ => by change (0 : Int) < 1; decide) K hK
  refine ⟨cutoff,fun n hn x hs hb => ?_⟩
  obtain ⟨i,p,q,hw,hv⟩ := hcover n hn x hs hb
  refine ⟨i,p,q,hw,?_⟩
  rw [← funext hv,unactWord_actWord]

end SAdicARRank

#print axioms SAdicARRank.unact_act
#print axioms SAdicARRank.act_unact
#print axioms SAdicARRank.unactWord_actWord
#print axioms SAdicARRank.actWord_unactWord
#print axioms SAdicARRank.eventual_dual_origin_cover

namespace SAdicARRank

theorem sumFin_swap (f : Fin d → Fin e → Int) :
    sumFin (fun i => sumFin (f i)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction d with
  | zero =>
    have he : (fun j : Fin e => sumFin (fun i : Fin 0 => f i j)) = fun _ => 0 := by
      funext j
      simp [sumFin]
    rw [he,sumFin_zero]
    simp [sumFin]
  | succ d ih =>
    have hleft : sumFin (fun i => sumFin (f i)) =
        sumFin (f 0) + sumFin (fun i : Fin d => sumFin (f i.succ)) := by
      simp [sumFin,List.ofFn_succ]
    have hright : (fun j => sumFin (fun i => f i j)) =
        (fun j => f 0 j + sumFin (fun i : Fin d => f i.succ j)) := by
      funext j
      simp [sumFin,List.ofFn_succ]
    rw [hleft,hright,sumFin_add,ih]

/-- The action on every integer vector, not merely on basis columns,
    is multiplication by the literal composed incidence matrix. -/
theorem actWord_literal_matrix (w : List (Fin d)) (v : Fin d → Int) (k : Fin d) :
    actWord w v k = sumFin (fun j => parikh (image w j) k * v j) := by
  induction w generalizing k with
  | nil =>
    change v k = sumFin (fun j => parikh [j] k * v j)
    have h : (fun j => parikh [j] k * v j) = fun j => if j=k then v k else 0 := by
      funext j
      by_cases hj : j=k
      · subst j; simp [parikh,unit]
      · simp [parikh,unit,hj,Ne.symm hj]
    rw [h,sumFin_single]
  | cons s w ih =>
    change act s (actWord w v) k =
      sumFin (fun j => parikh (expand s (image w j)) k * v j)
    have hp : (fun j => parikh (expand s (image w j)) k * v j) =
        fun j => act s (parikh (image w j)) k * v j := by
      funext j
      rw [act_parikh]
    rw [hp]
    by_cases hk : k=s
    · subst k
      simp only [act,eq_self,if_true]
      have he : actWord w v =
          fun i => sumFin (fun j => parikh (image w j) i * v j) := funext ih
      rw [he,sumFin_swap]
      have hh : (fun j => sumFin (fun i => parikh (image w j) i * v j)) =
          fun j => sumFin (parikh (image w j)) * v j := by
        funext j
        have hh' : (fun i => parikh (image w j) i * v j) =
            (fun i => v j * parikh (image w j) i) := by
          funext i
          exact Int.mul_comm _ _
        rw [hh',sumFin_const_mul,Int.mul_comm]
      rw [hh]
    · simp only [act,if_neg hk]
      exact ih k

end SAdicARRank

#print axioms SAdicARRank.actWord_literal_matrix
