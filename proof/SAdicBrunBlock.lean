import SAdicBrunSmall0
import SAdicBrunSmall1
import SAdicBrunSmall2
import SAdicBrunSmall3
import SAdicBrunSmall4
import SAdicBrunSmall5
import SAdicBrunSmall6
import SAdicBrunSmall7
import SAdicBrunSmall8
namespace BrunBlock
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem candidates_split : candidateList = chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++ chunk8 := by decide
theorem candidates_ok : candidateCheck candidateList = true := by
  rw [candidates_split]
  unfold candidateCheck
  simp only [List.all_append]
  simp only [show (chunk0.all fun (x,y,z) => checkPoint (max 1 (radius x y z)) x y z) = true from chunk0_ok, show (chunk1.all fun (x,y,z) => checkPoint (max 1 (radius x y z)) x y z) = true from chunk1_ok, show (chunk2.all fun (x,y,z) => checkPoint (max 1 (radius x y z)) x y z) = true from chunk2_ok, show (chunk3.all fun (x,y,z) => checkPoint (max 1 (radius x y z)) x y z) = true from chunk3_ok, show (chunk4.all fun (x,y,z) => checkPoint (max 1 (radius x y z)) x y z) = true from chunk4_ok, show (chunk5.all fun (x,y,z) => checkPoint (max 1 (radius x y z)) x y z) = true from chunk5_ok, show (chunk6.all fun (x,y,z) => checkPoint (max 1 (radius x y z)) x y z) = true from chunk6_ok, show (chunk7.all fun (x,y,z) => checkPoint (max 1 (radius x y z)) x y z) = true from chunk7_ok, show (chunk8.all fun (x,y,z) => checkPoint (max 1 (radius x y z)) x y z) = true from chunk8_ok, Bool.and_self]

#print axioms candidates_split
#print axioms candidates_ok
theorem full_drop (K x y z : Int) (p : List Nat) (i : Nat)
    (hK : 1 ≤ K) (h : cube K x y z) (hi : i < 3) (hl : literal p i)
    (ha : admissible (coords x y z p).1 (coords x y z p).2.1 (coords x y z p).2.2 i) :
    cube (K-1) (coords x y z p).1 (coords x y z p).2.1 (coords x y z p).2.2 :=
  by
    by_cases hh : 4 ≤ K
    · exact large_drop K x y z p i hh h hl (admissible_mixed _ _ _ i hi ha)
    · exact small_from_candidates K x y z p i (by omega) h hi hl ha candidates_ok

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem compact_labels : fastCompact.all (fun e => decide (e.2.2.2 < 3)) = true := by decide

theorem small_check_complete (K : Int) (xs : List Int) (hK : 1 ≤ K)
    (hx : ∀ x ∈ xs, -K ≤ x ∧ x ≤ K) : smallCheck K xs = true := by
  unfold smallCheck
  apply List.all_eq_true.mpr
  intro x hxm
  apply List.all_eq_true.mpr
  intro y hym
  apply List.all_eq_true.mpr
  intro z hzm
  unfold checkPoint
  apply List.all_eq_true.mpr
  intro e he
  have hi := of_decide_eq_true (List.all_eq_true.mp compact_labels e he)
  rw [fast_eq] at he
  obtain ⟨⟨p,i⟩,hp,heq⟩ := List.mem_map.mp he
  subst e
  apply decide_eq_true
  intro ha
  exact full_drop K x y z p i hK ⟨(hx x hxm).1,(hx x hxm).2,(hx y hym).1,(hx y hym).2,(hx z hzm).1,(hx z hzm).2⟩ hi hp ha

theorem small_1 : smallCheck 1 [-1,0,1] = true := by
  apply small_check_complete <;> simp <;> omega
theorem small_2 : smallCheck 2 [-2,-1,0,1,2] = true := by
  apply small_check_complete <;> simp <;> omega
theorem small_3 : smallCheck 3 [-3,-2,-1,0,1,2,3] = true := by
  apply small_check_complete <;> simp <;> omega
#print axioms small_check_complete
#print axioms small_1
#print axioms small_2
#print axioms small_3

theorem block_ratio (K x y z : Int) (p : List Nat) (i : Nat)
    (hK : 1 ≤ K) (h : cube K x y z) (hi : i < 3) (hl : literal p i)
    (ha : admissible (coords x y z p).1 (coords x y z p).2.1 (coords x y z p).2.2 i) :
    let (a,b,c) := coords x y z p
    cube (4*K) (5*a) (5*b) (5*c) := by
  have hs := full_drop K x y z p i hK h hi hl ha
  have hb := block_bound K x y z p i h hl (admissible_mixed _ _ _ i hi ha)
  dsimp [coords] at hb hs ⊢
  unfold cube at hs ⊢
  omega

/-- Normalize active receiving coordinate to a and copied coordinate to b.
    Every elementary literal prefix has correction t=0 or t=1 on a.
    The support premise excludes creation of a negative face from zero. -/
theorem gap_bound (K a b c t : Int) (i : Nat)
    (hK : 0 ≤ K) (h : cube K a b c) (ht : t = 0 ∨ t = 1)
    (ha : admissible (a+b-t) b c i) :
    cube (3*K) (a+b-t) b c := by
  unfold cube at h ⊢
  unfold admissible at ha
  omega

/-- A reverse window consists of five contracting blocks and one elementary
    gap, in any of six positions. No assumption about gaps outside this
    certified language is made. -/
theorem six_step_window (r0 r1 r2 r3 r4 r5 r6 : Int)
    (h0 : 1 ≤ r0) (hn : 0 ≤ r6)
    (h : (r1 ≤ 3*r0 ∧ 5*r2 ≤ 4*r1 ∧ 5*r3 ≤ 4*r2 ∧ 5*r4 ≤ 4*r3 ∧ 5*r5 ≤ 4*r4 ∧ 5*r6 ≤ 4*r5) ∨
         (5*r1 ≤ 4*r0 ∧ r2 ≤ 3*r1 ∧ 5*r3 ≤ 4*r2 ∧ 5*r4 ≤ 4*r3 ∧ 5*r5 ≤ 4*r4 ∧ 5*r6 ≤ 4*r5) ∨
         (5*r1 ≤ 4*r0 ∧ 5*r2 ≤ 4*r1 ∧ r3 ≤ 3*r2 ∧ 5*r4 ≤ 4*r3 ∧ 5*r5 ≤ 4*r4 ∧ 5*r6 ≤ 4*r5) ∨
         (5*r1 ≤ 4*r0 ∧ 5*r2 ≤ 4*r1 ∧ 5*r3 ≤ 4*r2 ∧ r4 ≤ 3*r3 ∧ 5*r5 ≤ 4*r4 ∧ 5*r6 ≤ 4*r5) ∨
         (5*r1 ≤ 4*r0 ∧ 5*r2 ≤ 4*r1 ∧ 5*r3 ≤ 4*r2 ∧ 5*r4 ≤ 4*r3 ∧ r5 ≤ 3*r4 ∧ 5*r6 ≤ 4*r5) ∨
         (5*r1 ≤ 4*r0 ∧ 5*r2 ≤ 4*r1 ∧ 5*r3 ≤ 4*r2 ∧ 5*r4 ≤ 4*r3 ∧ 5*r5 ≤ 4*r4 ∧ r6 ≤ 3*r5)) :
    3125*r6 ≤ 3072*r0 ∧ r6 < r0 := by
  rcases h with h|h|h|h|h|h <;> omega


theorem block_radius_ratio (x y z : Int) (p : List Nat) (i : Nat)
    (hi : i < 3) (hl : literal p i)
    (ha : admissible (coords x y z p).1 (coords x y z p).2.1 (coords x y z p).2.2 i) :
    5*radius (coords x y z p).1 (coords x y z p).2.1 (coords x y z p).2.2 ≤ 4*radius x y z := by
  by_cases h : 1 ≤ radius x y z
  · exact scaled_radius _ _ _ _ (block_ratio _ x y z p i h (radius_cube x y z) hi hl ha)
  · have hh := radius_cube x y z
    have hn := radius_nonnegative x y z
    unfold cube at hh
    have hx : x=0 ∧ y=0 ∧ z=0 := by omega
    obtain ⟨rfl,rfl,rfl⟩ := hx
    have h0 : 0 ≤ count p 0 := Int.ofNat_nonneg _
    have h1 : 0 ≤ count p 1 := Int.ofNat_nonneg _
    have h2 : 0 ≤ count p 2 := Int.ofNat_nonneg _
    unfold admissible coords at ha
    dsimp at ha
    unfold coords radius
    dsimp
    omega

def atCoord (x y z : Int) (i : Nat) := if i=0 then x else if i=1 then y else z
def elemCoord (x y z : Int) (i j : Nat) (t : Int) (k : Nat) : Int :=
  atCoord x y z k + if k=i then atCoord x y z j-t else 0

theorem elementary_radius_ratio (x y z t : Int) (i j k : Nat)
    (hi : i < 3) (hj : j < 3) (hne : i ≠ j)
    (ht : t=0 ∨ t=1)
    (ha : admissible (elemCoord x y z i j t 0) (elemCoord x y z i j t 1)
      (elemCoord x y z i j t 2) k) :
    radius (elemCoord x y z i j t 0) (elemCoord x y z i j t 1) (elemCoord x y z i j t 2) ≤ 3*radius x y z := by
  have h := radius_cube x y z
  have hn := radius_nonnegative x y z
  unfold cube at h
  have hi' : i=0 ∨ i=1 ∨ i=2 := by omega
  have hj' : j=0 ∨ j=1 ∨ j=2 := by omega
  apply cube_radius
  unfold cube admissible elemCoord atCoord at *
  rcases hi' with rfl|rfl|rfl <;> rcases hj' with rfl|rfl|rfl <;>
    simp at hne ha ⊢ <;> omega


/-- The actual elementary image has only empty or one-letter prefixes. -/
theorem elementary_prefix (i j k l : Nat) (p s : List Nat)
    (h : sub i j k = p ++ l::s) :
    p = [] ∨ p = [i] := by
  by_cases hk : k=j
  · simp [sub,hk] at h
    cases p with
    | nil => exact Or.inl rfl
    | cons a p =>
      cases p with
      | nil => simp at h; exact Or.inr (by simp [h.1])
      | cons b p => simp at h
  · simp [sub,hk] at h
    cases p with
    | nil => exact Or.inl rfl
    | cons a p => simp at h

theorem elementary_literal_radius (x y z : Int) (i j k l : Nat) (p s : List Nat)
    (hi : i < 3) (hj : j < 3) (hne : i ≠ j)
    (hl : sub i j k = p ++ l::s)
    (ha : admissible (elemCoord x y z i j (count p i) 0)
      (elemCoord x y z i j (count p i) 1) (elemCoord x y z i j (count p i) 2) l) :
    radius (elemCoord x y z i j (count p i) 0)
      (elemCoord x y z i j (count p i) 1) (elemCoord x y z i j (count p i) 2) ≤ 3*radius x y z := by
  apply elementary_radius_ratio x y z (count p i) i j l hi hj hne
  · rcases elementary_prefix i j k l p s hl with rfl|rfl <;> simp [count]
  · exact ha

def allowed (a b : Nat × Nat) : Bool := a == b || a.2 == b.1
def admissibleWord : List (Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | a::b::rest => allowed a b && admissibleWord (b::rest)
theorem block_admissible : admissibleWord word = true := by decide
/-- The five blocks followed by beta_01 form an explicit legal repeat window. -/
def exampleWindow := (List.replicate 5 word).flatten ++ [(0,1)]
theorem example_window_seam : admissibleWord (exampleWindow ++ exampleWindow) = true := by decide

#print axioms elementary_prefix
#print axioms elementary_literal_radius
#print axioms block_admissible
#print axioms example_window_seam

theorem elementary_incidence (x y z : Int) (i j k : Nat) (p : List Nat)
    (hi : i < 3) (hj : j < 3) (hk : k < 3) (hne : i ≠ j)
    (hp : p = [] ∨ p = [i]) :
    elemCoord x y z i j (count p i) k =
      x * count (sub i j 0) k + y * count (sub i j 1) k +
      z * count (sub i j 2) k - count p k := by
  have hi' : i=0 ∨ i=1 ∨ i=2 := by omega
  have hj' : j=0 ∨ j=1 ∨ j=2 := by omega
  have hk' : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases hi' with rfl|rfl|rfl <;> rcases hj' with rfl|rfl|rfl <;>
    rcases hk' with rfl|rfl|rfl <;> rcases hp with rfl|rfl <;>
    simp [sub,elemCoord,atCoord,count] at hne ⊢ <;> omega
#print axioms elementary_incidence

structure Face where
  x : Int
  y : Int
  z : Int
  label : Nat

def Face.rad (f : Face) := radius f.x f.y f.z

def valid (f : Face) : Prop :=
  f.label < 3 ∧ ∃ u v w : Int, 0 < u ∧ 0 < v ∧ 0 < w ∧
    0 ≤ height u v w f.x f.y f.z ∧ height u v w f.x f.y f.z < width u v w f.label

def BlockStep (f g : Face) : Prop :=
  f.label < 3 ∧ valid g ∧ ∃ p s : List Nat,
    image word f.label = p ++ g.label::s ∧
    (g.x,g.y,g.z) = coords f.x f.y f.z p

def GapStep (f g : Face) : Prop :=
  valid g ∧ ∃ (i j : Nat) (p s : List Nat), i < 3 ∧ j < 3 ∧ i ≠ j ∧
    sub i j f.label = p ++ g.label::s ∧
    g.x = elemCoord f.x f.y f.z i j (count p i) 0 ∧
    g.y = elemCoord f.x f.y f.z i j (count p i) 1 ∧
    g.z = elemCoord f.x f.y f.z i j (count p i) 2

theorem valid_admissible (f : Face) (h : valid f) : admissible f.x f.y f.z f.label := by
  rcases h with ⟨hi,u,v,w,hu,hv,hw,h0,h1⟩
  exact slab_admissible u v w f.x f.y f.z f.label hu hv hw hi h0 h1

theorem block_step_ratio (f g : Face) (h : BlockStep f g) : 5*g.rad ≤ 4*f.rad := by
  rcases h with ⟨hf,hg,p,s,hl,he⟩
  have ha := valid_admissible g hg
  have hx := congrArg Prod.fst he
  have hy := congrArg (fun t : Int × Int × Int => t.2.1) he
  have hz := congrArg (fun t : Int × Int × Int => t.2.2) he
  change g.x = (coords f.x f.y f.z p).1 at hx
  change g.y = (coords f.x f.y f.z p).2.1 at hy
  change g.z = (coords f.x f.y f.z p).2.2 at hz
  unfold Face.rad
  rw [hx,hy,hz] at ha ⊢
  exact block_radius_ratio f.x f.y f.z p g.label hg.1 (actual_literal _ hf _ _ _ hl) ha

theorem gap_step_ratio (f g : Face) (h : GapStep f g) : g.rad ≤ 3*f.rad := by
  rcases h with ⟨hg,i,j,p,s,hi,hj,hne,hl,hx,hy,hz⟩
  have ha := valid_admissible g hg
  unfold Face.rad
  rw [hx,hy,hz] at ha ⊢
  exact elementary_literal_radius f.x f.y f.z i j f.label g.label p s hi hj hne hl ha

def WindowTrace (f : Fin 7 → Face) (gap : Fin 6) : Prop :=
  ∀ i : Fin 6, if i = gap then GapStep (f (Fin.castSucc i)) (f i.succ)
    else BlockStep (f (Fin.castSucc i)) (f i.succ)

theorem literal_window_drop (f : Fin 7 → Face) (gap : Fin 6)
    (h : WindowTrace f gap) (h0 : 1 ≤ (f 0).rad) :
    3125*(f 6).rad ≤ 3072*(f 0).rad ∧ (f 6).rad < (f 0).rad := by
  have hn := radius_nonnegative (f 6).x (f 6).y (f 6).z
  apply six_step_window _ _ _ _ _ _ _ h0 hn
  have g : gap = 0 ∨ gap = 1 ∨ gap = 2 ∨ gap = 3 ∨ gap = 4 ∨ gap = 5 := by
    have hg := gap.isLt
    simp only [Fin.ext_iff]
    omega
  have hs (i : Fin 6) : if i = gap then (f i.succ).rad ≤ 3*(f (Fin.castSucc i)).rad
    else 5*(f i.succ).rad ≤ 4*(f (Fin.castSucc i)).rad := by
    have hh := h i
    by_cases he : i = gap
    · simp [he] at hh ⊢
      exact gap_step_ratio _ _ hh
    · simp [he] at hh ⊢
      exact block_step_ratio _ _ hh
  have h1 := hs 0
  have h2 := hs 1
  have h3 := hs 2
  have h4 := hs 3
  have h5 := hs 4
  have h6 := hs 5
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl <;> simp at h1 h2 h3 h4 h5 h6 <;>
    first | exact Or.inl ⟨h1,h2,h3,h4,h5,h6⟩ | exact Or.inr (Or.inl ⟨h1,h2,h3,h4,h5,h6⟩) |
      exact Or.inr (Or.inr (Or.inl ⟨h1,h2,h3,h4,h5,h6⟩)) |
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,h2,h3,h4,h5,h6⟩))) |
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,h2,h3,h4,h5,h6⟩)))) |
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1,h2,h3,h4,h5,h6⟩))))


theorem literal_window_scaled (f : Fin 7 → Face) (gap : Fin 6)
    (h : WindowTrace f gap) : 3125*(f 6).rad ≤ 3072*(f 0).rad := by
  have hn := radius_nonnegative (f 0).x (f 0).y (f 0).z
  change 0 ≤ (f 0).rad at hn
  by_cases h0 : 1 ≤ (f 0).rad
  · exact (literal_window_drop f gap h h0).1
  · have h0' : (f 0).rad = 0 := by omega
    have hz (i : Fin 6) (hi : (f (Fin.castSucc i)).rad = 0) : (f i.succ).rad = 0 := by
      have hh := h i
      have hn' := radius_nonnegative (f i.succ).x (f i.succ).y (f i.succ).z
      by_cases he : i = gap
      · rw [if_pos he] at hh
        have hr := gap_step_ratio _ _ hh
        change 0 ≤ (f i.succ).rad at hn'
        omega
      · rw [if_neg he] at hh
        have hr := block_step_ratio _ _ hh
        change 0 ≤ (f i.succ).rad at hn'
        omega
    have h1 := hz 0 h0'
    have h2 := hz 1 h1
    have h3 := hz 2 h2
    have h4 := hz 3 h3
    have h5 := hz 4 h4
    have h6 := hz 5 h5
    change (f 6).rad = 0 at h6
    omega

theorem repeated_window_capture (r : Nat → Int) (K : Nat)
    (hK : r 0 ≤ (K : Int)) (hn : ∀ n, 0 ≤ r n)
    (hs : ∀ n, 3125*r (n+1) ≤ 3072*r n) : r K = 0 := by
  have hb : ∀ n : Nat, r n ≤ max ((K : Int)-(n : Int)) 0 := by
    intro n
    induction n with
    | zero => simp; omega
    | succ n ih =>
      have ht := hs n
      have hnn := hn n
      have hnn' := hn (n+1)
      omega
  have hh := hb K
  have hnn := hn K
  omega

theorem literal_repeated_windows (f : Nat → Face) (K : Nat)
    (hK : (f 0).rad ≤ (K : Int))
    (h : ∀ n, ∃ (trace : Fin 7 → Face) (gap : Fin 6),
      WindowTrace trace gap ∧ trace 0 = f n ∧ trace 6 = f (n+1)) :
    (f K).x = 0 ∧ (f K).y = 0 ∧ (f K).z = 0 := by
  have hr : (f K).rad = 0 := by
    apply repeated_window_capture (fun n => (f n).rad) K hK
    · intro n; exact radius_nonnegative _ _ _
    · intro n
      obtain ⟨trace,gap,ht,h0,h6⟩ := h n
      have hh := literal_window_scaled trace gap ht
      rw [h0,h6] at hh
      exact hh
  have hc := radius_cube (f K).x (f K).y (f K).z
  change radius (f K).x (f K).y (f K).z = 0 at hr
  rw [hr] at hc
  unfold cube at hc
  omega
#print axioms literal_repeated_windows

#print axioms literal_window_scaled
#print axioms repeated_window_capture

#print axioms block_step_ratio
#print axioms gap_step_ratio
#print axioms literal_window_drop

#print axioms block_radius_ratio
#print axioms elementary_radius_ratio

#print axioms full_drop
#print axioms block_ratio
#print axioms gap_bound
#print axioms six_step_window


end BrunBlock
