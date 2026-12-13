import SAdicCarrier

namespace SAdicQuotient

open SAdicMass (pos neg)

def pMass : List Int → Int
  | [] => 0
  | a::xs => pos a + pMass xs

def nMass : List Int → Int
  | [] => 0
  | a::xs => neg a + nMass xs

theorem masses_nonnegative (xs : List Int) : 0 ≤ pMass xs ∧ 0 ≤ nMass xs := by
  induction xs with
  | nil => simp [pMass,nMass]
  | cons a xs ih =>
    have hp : 0 ≤ pos a := Int.le_max_right _ _
    have hn : 0 ≤ neg a := Int.le_max_right _ _
    simp only [pMass,nMass]
    omega

def within (B p n : Int) : Prop :=
  min p n ≤ B ∧ p ≤ 2*B+1 ∧ n ≤ 2*B+1

instance (B p n : Int) : Decidable (within B p n) := by
  unfold within
  infer_instance

theorem within_mono (B p n P N : Int) (hp : p ≤ P) (hn : n ≤ N)
    (h : within B P N) : within B p n := by
  unfold within at *
  omega

/-- Exact inclusive integer interval from the canonical signed-prefix walk. -/
def choices (lo hi : Int) : List Int :=
  (List.range (hi-lo+1).toNat).map (fun (k : Nat) => lo + (k : Int))

theorem choices_iff (lo hi a : Int) : a ∈ choices lo hi ↔ lo ≤ a ∧ a ≤ hi := by
  simp only [choices,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨k,hk,he⟩
    omega
  · rintro ⟨hl,hh⟩
    refine ⟨(a-lo).toNat,?_,?_⟩ <;> omega

/-- Proof-plane counterpart of the prefix generator. Accumulated signed
    budgets are carried explicitly; an invalid prefix has no descendants. -/
def generate (B : Int) : Nat → Int → Int → List (List Int)
  | 0,p,n => if within B p n then [[]] else []
  | d+1,p,n =>
    if within B p n then
      (choices (n-(2*B+1)) ((2*B+1)-p)).flatMap fun a =>
        (generate B d (p+pos a) (n+neg a)).map (fun xs => a::xs)
    else []

theorem generate_iff (B : Int) (d : Nat) (p n : Int) (xs : List Int) :
    xs ∈ generate B d p n ↔
      xs.length = d ∧ within B (p+pMass xs) (n+nMass xs) := by
  induction d generalizing p n xs with
  | zero =>
    cases xs <;> simp [generate,pMass,nMass]
  | succ d ih =>
    cases xs with
    | nil =>
      by_cases h : within B p n <;> simp [generate,h]
    | cons a xs =>
      constructor
      · intro h
        by_cases hpn : within B p n
        · simp only [generate,if_pos hpn,List.mem_flatMap,List.mem_map] at h
          obtain ⟨b,_,ys,hys,he⟩ := h
          cases he
          have hh := (ih _ _ _).mp hys
          simp only [List.length_cons,pMass,nMass]
          exact ⟨by omega, by simpa [Int.add_assoc] using hh.2⟩
        · simp [generate,hpn] at h
      · rintro ⟨hlen,hfull⟩
        have hx := masses_nonnegative xs
        have hp : 0 ≤ pos a := Int.le_max_right _ _
        have hn : 0 ≤ neg a := Int.le_max_right _ _
        simp only [pMass,nMass] at hfull
        have hpn : within B p n :=
          within_mono B p n _ _ (by omega) (by omega) hfull
        have hnext : within B (p+pos a+pMass xs) (n+neg a+nMass xs) := by
          simpa [Int.add_assoc] using hfull
        have ha : a ≤ pos a := Int.le_max_left _ _
        have hb : -a ≤ neg a := Int.le_max_left _ _
        have hbds := hfull
        unfold within at hbds
        simp only [generate,if_pos hpn,List.mem_flatMap,List.mem_map]
        refine ⟨a,(choices_iff _ _ _).mpr ⟨by omega,by omega⟩,xs,?_,rfl⟩
        exact (ih _ _ _).mpr ⟨by simp at hlen; exact hlen,hnext⟩

/-- The closed signed-budget support, exactly the raw vectors the
    canonical signed walker is intended to enumerate. -/
theorem vector_support (B : Int) (d : Nat) (xs : List Int) :
    xs ∈ generate B d 0 0 ↔
      xs.length = d ∧ within B (pMass xs) (nMass xs) := by
  simpa using generate_iff B d 0 0 xs


abbrev Face := List Int × Nat

def slab (x : List Int) (j : Nat) : Prop :=
  nMass x ≤ 2*pMass x ∧
  (if 0 < x.getD j 0 then pMass x - 1 < 2*nMass x
   else pMass x < 2*(nMass x+1))

def supported (B : Int) (d : Nat) (f : Face) : Prop :=
  f.1.length = d ∧ f.2 < d ∧ within B (pMass f.1) (nMass f.1) ∧ slab f.1 f.2

instance (x : List Int) (j : Nat) : Decidable (slab x j) := by
  unfold slab
  split <;> infer_instance

instance (B : Int) (d : Nat) (f : Face) : Decidable (supported B d f) := by
  unfold supported
  infer_instance

def faces (B : Int) (d : Nat) : List Face :=
  (generate B d 0 0).flatMap fun x =>
    ((List.range d).filter (fun j => decide (slab x j))).map (fun j => (x,j))

theorem faces_iff (B : Int) (d : Nat) (f : Face) :
    f ∈ faces B d ↔ supported B d f := by
  rcases f with ⟨x,j⟩
  simp only [faces,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
    decide_eq_true_eq,Prod.mk.injEq,supported]
  constructor
  · rintro ⟨y,hy,k,⟨hk,hs⟩,rfl,rfl⟩
    have h := (vector_support B d y).mp hy
    exact ⟨h.1,hk,h.2,hs⟩
  · rintro ⟨hd,hj,hm,hs⟩
    exact ⟨x,(vector_support B d x).mpr ⟨hd,hm⟩,j,⟨hj,hs⟩,rfl,rfl⟩

/-- Literal right-AR composite, with the first directive label outermost. -/
def blockWord {α : Type} [DecidableEq α] : List α → α → List α
  | [],j => [j]
  | s::ss,j => (blockWord ss j).flatMap (SAdicMass.arImage s)

theorem block_relabel {α β : Type} [DecidableEq α] [DecidableEq β]
    (p : α → β) (inj : ∀ x y, p x = p y ↔ x = y)
    (w : List α) (j : α) :
    (blockWord w j).map p = blockWord (w.map p) (p j) := by
  induction w with
  | nil => rfl
  | cons s ss ih =>
    simp only [blockWord,List.map_cons]
    rw [SAdicMass.expand_relabel p inj,ih]

theorem parikh_relabel {α β : Type} [DecidableEq α] [DecidableEq β]
    (p : α → β) (inj : ∀ x y, p x = p y ↔ x = y)
    (w : List α) (i : α) :
    (w.map p).count (p i) = w.count i := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases h : a = i
    · subst a
      simp [List.count_cons,ih]
    · have hn : p a ≠ p i := fun e => h ((inj a i).mp e)
      simp [List.count_cons,h,hn,ih]

/-- The actual incidence action Mx, using literal column counts. -/
def matrixCoord (d : Nat) (order : List Nat) (x : List Int) (i : Nat) : Int :=
  ((List.range d).map fun j => x.getD j 0 * ((blockWord order j).count i : Int)).sum

def ancestor (d : Nat) (order : List Nat) (x : List Int) (p : List Nat) (i : Nat) : Face :=
  ((List.range d).map fun k => matrixCoord d order x k - (p.count k : Int),i)

/-- Enumerate every supported edge, explicitly retaining the selected prefix. -/
def outgoing (B : Int) (d : Nat) (order : List Nat) (src : Face) : List Face :=
  ((SAdicCarrier.occurrences (blockWord order src.2)).map
      (fun pi => ancestor d order src.1 pi.1 pi.2)).filter (fun dst => decide (supported B d dst))

theorem outgoing_iff (B : Int) (d : Nat) (order : List Nat) (src dst : Face) :
    dst ∈ outgoing B d order src ↔
    supported B d dst ∧ ∃ p i s, blockWord order src.2 = p ++ i::s ∧
      dst = ancestor d order src.1 p i := by
  simp only [outgoing,List.mem_filter,List.mem_map,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨p,i⟩,hm,he⟩,hs⟩
    obtain ⟨s,hl⟩ := SAdicCarrier.occurrence_sound _ _ _ hm
    exact ⟨hs,p,i,s,hl,he.symm⟩
  · rintro ⟨hs,p,i,s,hl,he⟩
    refine ⟨⟨(p,i),?_,he.symm⟩,hs⟩
    rw [hl]
    exact SAdicCarrier.occurrence_complete _ _ _

/-- The actual normalized key: distinguished coordinate and sorted rest. -/
def orbit (f : Face) : List Int :=
  f.1.getD f.2 0 ::
    (((List.range f.1.length).filter (fun k => k != f.2)).map
      (fun k => f.1.getD k 0)).mergeSort

def quotientEdges (B : Int) (d : Nat) (order : List Nat) : List (List Int × List Int) :=
  (faces B d).flatMap fun src =>
    (outgoing B d order src).map fun dst => (orbit src,orbit dst)

theorem literal_quotient_edge (B : Int) (d : Nat) (order : List Nat)
    (src dst : Face) (p s : List Nat) (i : Nat)
    (hs : supported B d src) (hd : supported B d dst)
    (hl : blockWord order src.2 = p ++ i::s)
    (he : dst = ancestor d order src.1 p i) :
    (orbit src,orbit dst) ∈ quotientEdges B d order := by
  apply List.mem_flatMap.mpr
  refine ⟨src,(faces_iff B d src).mpr hs,?_⟩
  exact List.mem_map.mpr ⟨dst,(outgoing_iff B d order src dst).mpr
    ⟨hd,p,i,s,hl,he⟩,rfl⟩

end SAdicQuotient

#print axioms SAdicQuotient.masses_nonnegative
#print axioms SAdicQuotient.within_mono
#print axioms SAdicQuotient.choices_iff
#print axioms SAdicQuotient.generate_iff
#print axioms SAdicQuotient.vector_support
#print axioms SAdicQuotient.faces_iff
#print axioms SAdicQuotient.block_relabel
#print axioms SAdicQuotient.parikh_relabel
#print axioms SAdicQuotient.outgoing_iff
#print axioms SAdicQuotient.literal_quotient_edge
