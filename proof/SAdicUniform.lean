import Lean
import Std

namespace SAdic

/-! Exact finite mass transfer. A factor retains keep/(keep+lost).
The inputs are integer lengths of actual cells, not probabilities. -/

structure Factor where
  keep : Nat
  lost : Nat

def Factor.den (f : Factor) : Nat := f.keep + f.lost

structure Cell where
  parent : Nat
  witness : Nat
  bad : Nat

def ValidCell (f : Factor) (c : Cell) : Prop :=
  f.lost * c.parent ≤ f.den * c.witness ∧
  c.bad + c.witness ≤ c.parent

theorem cell_retention (f : Factor) (c : Cell) (h : ValidCell f c) :
    f.den * c.bad ≤ f.keep * c.parent := by
  rcases h with ⟨hc, hp⟩
  have h0 := Nat.mul_le_mul_left f.den hp
  rw [Nat.mul_add] at h0
  have h1 := Nat.add_le_add_left hc (f.den * c.bad)
  have h2 : f.den * c.bad + f.lost * c.parent ≤ f.den * c.parent :=
    Nat.le_trans h1 h0
  have hd : f.den * c.parent = f.keep * c.parent + f.lost * c.parent := by
    simp [Factor.den, Nat.add_mul]
  rw [hd] at h2
  omega

def parentMass : List Cell → Nat
  | [] => 0
  | c :: cs => c.parent + parentMass cs

def badMass : List Cell → Nat
  | [] => 0
  | c :: cs => c.bad + badMass cs

theorem partition_retention (f : Factor) (cs : List Cell) :
    (∀ c ∈ cs, ValidCell f c) →
    f.den * badMass cs ≤ f.keep * parentMass cs := by
  induction cs with
  | nil => simp [parentMass, badMass]
  | cons c cs ih =>
    intro h
    have hc := cell_retention f c (h c (by simp))
    have ht : ∀ x ∈ cs, ValidCell f x := by
      intro x hx
      exact h x (by simp [hx])
    have hs := ih ht
    simpa [parentMass, badMass, Nat.mul_add] using Nat.add_le_add hc hs

def ofDen (loss den : Nat) : Factor := ⟨den-loss, loss⟩

theorem ofDen_den (loss den : Nat) (h : loss ≤ den) :
    (ofDen loss den).den = den := by
  simp [ofDen, Factor.den, Nat.sub_add_cancel h]

theorem valid_of_length (loss den : Nat) (c : Cell)
    (hl : loss ≤ den)
    (hcover : loss * c.parent ≤ den * c.witness)
    (hpart : c.bad + c.witness ≤ c.parent) :
    ValidCell (ofDen loss den) c := by
  unfold ValidCell
  rw [ofDen_den loss den hl]
  exact ⟨hcover, hpart⟩

/-- A time-dependent schedule of actual retained-mass comparisons. -/
def Retains : List Factor → Nat → Nat → Prop
  | [], b, c => c = b
  | f :: fs, b, c =>
      ∃ mid, f.den * mid ≤ f.keep * b ∧ Retains fs mid c

def denProduct : List Factor → Nat
  | [] => 1
  | f :: fs => f.den * denProduct fs

def keepProduct : List Factor → Nat
  | [] => 1
  | f :: fs => f.keep * keepProduct fs

theorem schedule_retention (fs : List Factor) :
    ∀ b c, Retains fs b c → denProduct fs * c ≤ keepProduct fs * b := by
  induction fs with
  | nil =>
    intro b c h
    simp [Retains] at h
    simp [denProduct, keepProduct, h]
  | cons f fs ih =>
    intro b c h
    rcases h with ⟨mid, hfirst, htail⟩
    have ht := ih mid c htail
    calc
      denProduct (f :: fs) * c = f.den * (denProduct fs * c) := by
        simp [denProduct, Nat.mul_assoc]
      _ ≤ f.den * (keepProduct fs * mid) := Nat.mul_le_mul_left _ ht
      _ = keepProduct fs * (f.den * mid) := by ac_rfl
      _ ≤ keepProduct fs * (f.keep * b) := Nat.mul_le_mul_left _ hfirst
      _ = keepProduct (f :: fs) * b := by
        simp [keepProduct, Nat.mul_assoc, Nat.mul_comm]

theorem den_replicate (f : Factor) (n : Nat) :
    denProduct (List.replicate n f) = f.den ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, denProduct, ih, Nat.pow_succ, Nat.mul_comm]

theorem keep_replicate (f : Factor) (n : Nat) :
    keepProduct (List.replicate n f) = f.keep ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, keepProduct, ih, Nat.pow_succ, Nat.mul_comm]

theorem uniform_retention (f : Factor) (n b c : Nat)
    (h : Retains (List.replicate n f) b c) :
    f.den ^ n * c ≤ f.keep ^ n * b := by
  simpa only [den_replicate, keep_replicate] using schedule_retention _ b c h

/-- The exact AR rational factor from PR 21; no local matching premise is hidden. -/
def arFactor : Factor := ⟨57341, 3⟩

theorem ar_retention (n b c : Nat) (h : Retains (List.replicate n arFactor) b c) :
    57344 ^ n * c ≤ 57341 ^ n * b := by
  simpa only [arFactor, Factor.den] using uniform_retention arFactor n b c h

/-! Literal witness binding. Prefix vectors are integer counts on Fin d,
and a matched child is an actual list occurrence, not just an equal length. -/

def parikh {d : Nat} : List (Fin d) → Fin d → Int
  | [], _ => 0
  | a :: w, i => (if a = i then 1 else 0) + parikh w i

theorem parikh_append {d : Nat} (u v : List (Fin d)) (i : Fin d) :
    parikh (u ++ v) i = parikh u i + parikh v i := by
  induction u with
  | nil => simp [parikh]
  | cons a u ih => simp [parikh, ih, Int.add_assoc]

def dot : (d : Nat) → (Fin d → Int) → (Fin d → Int) → Int
  | 0, _, _ => 0
  | n+1, h, p =>
      h ⟨0, Nat.zero_lt_succ n⟩ * p ⟨0, Nat.zero_lt_succ n⟩ +
      dot n (fun i => h i.succ) (fun i => p i.succ)

theorem dot_add (d : Nat) (h p q : Fin d → Int) :
    dot d h (fun i => p i + q i) = dot d h p + dot d h q := by
  induction d with
  | zero => simp [dot]
  | succ n ih =>
    simp only [dot, Int.mul_add, ih]
    omega

structure LiteralWitness {d : Nat} (top bottom : List (Fin d)) (z : Fin d → Int) where
  label : Fin d
  preTop : List (Fin d)
  preBot : List (Fin d)
  postTop : List (Fin d)
  postBot : List (Fin d)
  topOccurrence : top = preTop ++ label :: postTop
  botOccurrence : bottom = preBot ++ label :: postBot
  fullOffset : ∀ i, z i + parikh preBot i = parikh preTop i

theorem witness_aligned {d : Nat} {top bottom : List (Fin d)} {z : Fin d → Int}
    (w : LiteralWitness top bottom z) (h : Fin d → Int) :
    dot d h z + dot d h (parikh w.preBot) = dot d h (parikh w.preTop) := by
  have he : (fun i => z i + parikh w.preBot i) = parikh w.preTop :=
    funext w.fullOffset
  calc
    dot d h z + dot d h (parikh w.preBot) =
        dot d h (fun i => z i + parikh w.preBot i) := (dot_add d h _ _).symm
    _ = dot d h (parikh w.preTop) := congrArg (dot d h) he

/-! Exact obstruction: constant runs of the right AR binary generator
0 -> 0, 1 -> 10 have no full-position common child of the first parents. -/

inductive BitLetter where
  | zero
  | one
  deriving DecidableEq, Repr

def inflateZero : List BitLetter → List BitLetter
  | [] => []
  | .zero :: w => .zero :: inflateZero w
  | .one :: w => .one :: .zero :: inflateZero w

def iterZero : Nat → List BitLetter → List BitLetter
  | 0, w => w
  | n+1, w => inflateZero (iterZero n w)

theorem inflate_replicate_zero (n : Nat) :
    inflateZero (List.replicate n BitLetter.zero) = List.replicate n BitLetter.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, inflateZero, ih]

theorem iter_zero (n : Nat) : iterZero n [.zero] = [.zero] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterZero, ih, inflateZero]

theorem iter_one (n : Nat) :
    iterZero n [.one] = BitLetter.one :: List.replicate n BitLetter.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterZero, ih, inflateZero, inflate_replicate_zero, List.replicate_succ]

abbrev Tag := (Nat × Nat) × BitLetter

def advance : (Nat × Nat) → BitLetter → Nat × Nat
  | (p,q), .zero => (p+1,q)
  | (p,q), .one => (p,q+1)

def tagsFrom (p : Nat × Nat) : List BitLetter → List Tag
  | [] => []
  | a :: w => (p,a) :: tagsFrom (advance p a) w

theorem tag_second (w : List BitLetter) (p : Nat × Nat) (t : Tag) :
    t ∈ tagsFrom p w → p.2 ≤ t.1.2 := by
  induction w generalizing p with
  | nil => simp [tagsFrom]
  | cons a w ih =>
    intro h
    simp only [tagsFrom, List.mem_cons] at h
    rcases h with he | ht
    · simp [he]
    · have htail := ih (advance p a) ht
      have hp : p.2 ≤ (advance p a).2 := by
        cases p
        cases a <;> simp [advance]
      exact Nat.le_trans hp htail

def HasCommonTag (u v : List BitLetter) : Prop :=
  ∃ t : Tag, t ∈ tagsFrom (0,0) u ∧ t ∈ tagsFrom (0,0) v

theorem constant_run_no_match (n : Nat) :
    ¬ HasCommonTag (iterZero n [.zero]) (iterZero n [.one]) := by
  rw [iter_zero, iter_one]
  intro h
  rcases h with ⟨t, ht, hb⟩
  have he : t = ((0,0), BitLetter.zero) := by
    simpa [tagsFrom, advance] using ht
  subst t
  simp only [tagsFrom, List.mem_cons, advance] at hb
  rcases hb with hb | hb
  · cases hb
  · have h2 := tag_second (List.replicate n BitLetter.zero) (0,1)
        ((0,0), BitLetter.zero) hb
    simp at h2

/-! Every binary right AR directive, even with unbounded constant runs,
has exactly the two initial unmatched tags for the swap seeds. -/

def inflateOne : List BitLetter → List BitLetter
  | [] => []
  | .zero :: w => .zero :: .one :: inflateOne w
  | .one :: w => .one :: inflateOne w

def inflateBit : BitLetter → List BitLetter → List BitLetter
  | .zero, w => inflateZero w
  | .one, w => inflateOne w

def evalDirective : List BitLetter → List BitLetter → List BitLetter
  | [], w => w
  | a :: rest, w => inflateBit a (evalDirective rest w)

theorem nonerasing_length (a : BitLetter) (w : List BitLetter) :
    w.length ≤ (inflateBit a w).length := by
  induction w with
  | nil => cases a <;> simp [inflateBit, inflateZero, inflateOne]
  | cons b w ih =>
    cases a <;> cases b <;> simp [inflateBit, inflateZero, inflateOne] at ih ⊢ <;> omega

theorem binary_common_tail (directive : List BitLetter) :
    ∃ tail : List BitLetter,
      evalDirective directive [.zero,.one] = .zero :: .one :: tail ∧
      evalDirective directive [.one,.zero] = .one :: .zero :: tail ∧
      directive.length ≤ tail.length := by
  induction directive with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons a rest ih =>
    rcases ih with ⟨tail,ht,hb,hlen⟩
    refine ⟨a :: inflateBit a tail, ?_, ?_, ?_⟩
    · simp only [evalDirective, ht]
      cases a <;> rfl
    · simp only [evalDirective, hb]
      cases a <;> rfl
    · have hm := nonerasing_length a tail
      simp only [List.length_cons]
      omega

def countMissing (v : List Tag) : List Tag → Nat
  | [] => 0
  | t :: ts => (if t ∈ v then 0 else 1) + countMissing v ts

theorem countMissing_zero (v ts : List Tag)
    (h : ∀ t ∈ ts, t ∈ v) : countMissing v ts = 0 := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    have ha : a ∈ v := h a (by simp)
    have ht : ∀ t ∈ ts, t ∈ v := by
      intro t ht
      exact h t (by simp [ht])
    simp [countMissing, ha, ih ht]

def defect (u v : List BitLetter) : Nat :=
  countMissing (tagsFrom (0,0) v) (tagsFrom (0,0) u)

theorem binary_defect_two (w : List BitLetter) :
    defect (.zero :: .one :: w) (.one :: .zero :: w) = 2 := by
  let bottom := tagsFrom (0,0) (.one :: .zero :: w)
  have h0 : ((0,0), BitLetter.zero) ∉ bottom := by
    intro h
    change ((0,0), BitLetter.zero) ∈ tagsFrom (0,0) (.one :: .zero :: w) at h
    simp only [tagsFrom, advance, List.mem_cons] at h
    rcases h with he | he | ht
    · cases he
    · cases he
    · have hh := tag_second w (1,1) ((0,0), BitLetter.zero) ht
      simp at hh
  have h1 : ((1,0), BitLetter.one) ∉ bottom := by
    intro h
    change ((1,0), BitLetter.one) ∈ tagsFrom (0,0) (.one :: .zero :: w) at h
    simp only [tagsFrom, advance, List.mem_cons] at h
    rcases h with he | he | ht
    · cases he
    · cases he
    · have hh := tag_second w (1,1) ((1,0), BitLetter.one) ht
      simp at hh
  have ht : countMissing bottom (tagsFrom (1,1) w) = 0 := by
    apply countMissing_zero
    intro t h
    change t ∈ tagsFrom (0,0) (.one :: .zero :: w)
    change t ∈ (((0,0),BitLetter.one) :: ((0,1),BitLetter.zero) :: tagsFrom (1,1) w)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  change countMissing bottom (((0,0),BitLetter.zero) :: ((1,0),BitLetter.one) :: tagsFrom (1,1) w) = 2
  simp [countMissing, h0, h1, ht]

theorem binary_directive_defect (directive : List BitLetter) :
    defect (evalDirective directive [.zero,.one])
      (evalDirective directive [.one,.zero]) = 2 ∧
    directive.length + 2 ≤ (evalDirective directive [.zero,.one]).length := by
  rcases binary_common_tail directive with ⟨tail,ht,hb,hlen⟩
  rw [ht, hb]
  exact ⟨binary_defect_two tail, by simp only [List.length_cons]; omega⟩


end SAdic

#print axioms SAdic.cell_retention
#print axioms SAdic.partition_retention
#print axioms SAdic.valid_of_length
#print axioms SAdic.schedule_retention
#print axioms SAdic.uniform_retention
#print axioms SAdic.ar_retention
#print axioms SAdic.parikh_append
#print axioms SAdic.dot_add
#print axioms SAdic.witness_aligned
#print axioms SAdic.constant_run_no_match

#print axioms SAdic.binary_common_tail
#print axioms SAdic.binary_defect_two
#print axioms SAdic.binary_directive_defect
