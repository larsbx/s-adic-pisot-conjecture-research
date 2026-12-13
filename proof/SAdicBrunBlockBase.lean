import Std
namespace BrunBlock

def sub (i j : Nat) (k : Nat) : List Nat :=
  if k = j then [i,j] else [k]
def word : List (Nat × Nat) := List.replicate 4 [(0,1),(1,2),(2,0)] |>.flatten
def image (w : List (Nat × Nat)) (j : Nat) : List Nat :=
  match w with
  | [] => [j]
  | (a,b)::ws => (image ws j).flatMap (sub a b)
def prefixes : List Nat → List (List Nat × Nat)
  | [] => []
  | a::as => ([],a) :: (prefixes as).map (fun (p,i) => (a::p,i))
def count (p : List Nat) (i : Nat) : Int := p.count i
def literal (p : List Nat) (i : Nat) : Prop :=
  (p,i) ∈ ([0,1,2].flatMap fun j => prefixes (image word j))
def table := [0,1,2].flatMap fun j => prefixes (image word j)
theorem literal_table (p : List Nat) (i : Nat) (h : literal p i) : (p,i) ∈ table := h
def bounds (p : List Nat) : Prop :=
  let a := count p 0;
  let b := count p 1;
  let c := count p 2;
  -54 ≤ 28*a-41*b ∧ 28*a-41*b ≤ 54 ∧
  -30 ≤ 13*a-28*c ∧ 13*a-28*c ≤ 30 ∧
  -54 ≤ 28*b-41*c ∧ 28*b-41*c ≤ 54

instance (p : List Nat) : Decidable (bounds p) := by unfold bounds; infer_instance
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem table_check : table.all (fun e => decide (bounds e.1)) = true := by decide
theorem table_bounds : ∀ e ∈ table, bounds e.1 := by
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp table_check e he)

theorem literal_bounds (p : List Nat) (i : Nat) (h : literal p i) : bounds p :=
  table_bounds (p,i) (literal_table p i h)

def coords (x y z : Int) (p : List Nat) : Int × Int × Int :=
  (60*x+28*y+41*z-count p 0, 41*x+19*y+28*z-count p 1,
    28*x+13*y+19*z-count p 2)
def cube (K x y z : Int) : Prop :=
  -K ≤ x ∧ x ≤ K ∧ -K ≤ y ∧ y ≤ K ∧ -K ≤ z ∧ z ≤ K
def mixed (a b c : Int) : Prop :=
  (a ≤ 0 ∨ b ≤ 0 ∨ c ≤ 0) ∧ (0 ≤ a ∨ 0 ≤ b ∨ 0 ≤ c)

theorem affine (K x y z a b c : Int)
    (h : cube K x y z)
    (h1 : -54 ≤ 28*(60*x+28*y+41*z-a)-41*(41*x+19*y+28*z-b))
    (h2 : 28*(60*x+28*y+41*z-a)-41*(41*x+19*y+28*z-b) ≤ 54)
    (h3 : -30 ≤ 13*(60*x+28*y+41*z-a)-28*(28*x+13*y+19*z-c))
    (h4 : 13*(60*x+28*y+41*z-a)-28*(28*x+13*y+19*z-c) ≤ 30)
    (h5 : -54 ≤ 28*(41*x+19*y+28*z-b)-41*(28*x+13*y+19*z-c))
    (h6 : 28*(41*x+19*y+28*z-b)-41*(28*x+13*y+19*z-c) ≤ 54)
    (hm : mixed a b c) :
    13*a ≤ 5*K+30 ∧ -13*a ≤ 5*K+30 ∧
    13*b ≤ 5*K+30 ∧ -13*b ≤ 5*K+30 ∧
    13*c ≤ 5*K+30 ∧ -13*c ≤ 5*K+30 := by
  unfold cube at h
  unfold mixed at hm
  rcases h with ⟨hx,hx',hy,hy',hz,hz'⟩
  rcases hm with ⟨hn,hp⟩
  rcases hn with hn|hn|hn <;> rcases hp with hp|hp|hp <;> omega

theorem block_bound (K x y z : Int) (p : List Nat) (i : Nat)
    (h : cube K x y z) (hl : literal p i)
    (hm : mixed (coords x y z p).1 (coords x y z p).2.1 (coords x y z p).2.2) :
    let (a,b,c) := coords x y z p
    13*a ≤ 5*K+30 ∧ -13*a ≤ 5*K+30 ∧
    13*b ≤ 5*K+30 ∧ -13*b ≤ 5*K+30 ∧
    13*c ≤ 5*K+30 ∧ -13*c ≤ 5*K+30 := by
  have hb := literal_bounds p i hl
  unfold bounds at hb
  dsimp [coords] at hm ⊢
  rcases hb with ⟨h1,h2,h3,h4,h5,h6⟩
  apply affine K x y z _ _ _ h <;> omega

theorem large_drop (K x y z : Int) (p : List Nat) (i : Nat)
    (hK : 4 ≤ K) (h : cube K x y z) (hl : literal p i)
    (hm : mixed (coords x y z p).1 (coords x y z p).2.1 (coords x y z p).2.2) :
    let (a,b,c) := coords x y z p
    cube (K-1) a b c := by
  have hb := block_bound K x y z p i h hl hm
  dsimp only at hb ⊢
  unfold cube
  omega

def literalMatrices : List (List Int) :=
  [0,1,2].map fun i => [0,1,2].map fun j => count (image word j) i
theorem literal_matrix : literalMatrices = [[60,28,41],[41,19,28],[28,13,19]] := by decide

def admissible (a b c : Int) (i : Nat) : Prop :=
  ((a < 0 ∨ b < 0 ∨ c < 0) ∧ (0 < a ∨ 0 < b ∨ 0 < c)) ∨
  (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ (if i=0 then a else if i=1 then b else c)=0)
instance (a b c : Int) (i : Nat) : Decidable (admissible a b c i) := by
  unfold admissible; infer_instance
instance (K x y z : Int) : Decidable (cube K x y z) := by unfold cube; infer_instance

def compact := table.map fun (p,i) => (count p 0,count p 1,count p 2,i)
def compactWalk (a b c : Int) : List Nat → List (Int × Int × Int × Nat)
  | [] => []
  | i::is => (a,b,c,i) :: compactWalk (a + if i=0 then 1 else 0)
      (b + if i=1 then 1 else 0) (c + if i=2 then 1 else 0) is

def fastCompact := [0,1,2].flatMap fun j => compactWalk 0 0 0 (image word j)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fast_eq : fastCompact = compact := by decide

def checkPoint (K x y z : Int) : Bool :=
  fastCompact.all fun (a,b,c,i) =>
    let u := 60*x+28*y+41*z-a
    let v := 41*x+19*y+28*z-b
    let w := 28*x+13*y+19*z-c
    decide (admissible u v w i → cube (K-1) u v w)

def smallCheck (K : Int) (xs : List Int) : Bool :=
  xs.all fun x => xs.all fun y => xs.all (checkPoint K x y)

theorem small_sound (K x y z : Int) (xs : List Int)
    (hc : smallCheck K xs = true) (hx : x ∈ xs) (hy : y ∈ xs) (hz : z ∈ xs)
    (p : List Nat) (i : Nat) (hl : literal p i)
    (ha : admissible (coords x y z p).1 (coords x y z p).2.1 (coords x y z p).2.2 i) :
    cube (K-1) (coords x y z p).1 (coords x y z p).2.1 (coords x y z p).2.2 := by
  unfold smallCheck at hc
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc x hx) y hy) z hz
  unfold checkPoint at h
  rw [fast_eq] at h
  have he : (count p 0,count p 1,count p 2,i) ∈ compact :=
    List.mem_map.mpr ⟨(p,i),literal_table p i hl,rfl⟩
  have hh := List.all_eq_true.mp h _ he
  exact (of_decide_eq_true hh) ha

theorem prefix_complete (p s : List Nat) (i : Nat) :
    (p,i) ∈ prefixes (p ++ i::s) := by
  induction p with
  | nil => simp [prefixes]
  | cons a p ih =>
    simp only [List.cons_append,prefixes,List.mem_cons,List.mem_map]
    exact Or.inr ⟨(p,i),ih,rfl⟩

theorem actual_literal (j : Nat) (hj : j < 3) (p s : List Nat) (i : Nat)
    (hw : image word j = p ++ i::s) : literal p i := by
  unfold literal
  apply List.mem_flatMap.mpr
  refine ⟨j,?_,?_⟩
  · simp; omega
  · rw [hw]; exact prefix_complete p s i

theorem admissible_mixed (a b c : Int) (i : Nat) (hi : i < 3)
    (h : admissible a b c i) : mixed a b c := by
  unfold admissible at h
  unfold mixed
  rcases h with h|h
  · omega
  · rcases h with ⟨ha,hb,hc,hh⟩
    by_cases h0 : i = 0
    · simp [h0] at hh; omega
    · by_cases h1 : i = 1 <;> simp [h0,h1] at hh <;> omega

def height (u v w a b c : Int) := u*a+v*b+w*c
def width (u v w : Int) (i : Nat) := if i=0 then u else if i=1 then v else w

theorem slab_admissible (u v w a b c : Int) (i : Nat)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hi : i < 3)
    (h0 : 0 ≤ height u v w a b c)
    (h1 : height u v w a b c < width u v w i) :
    admissible a b c i := by
  unfold height width at *
  unfold admissible
  by_cases hn : a < 0 ∨ b < 0 ∨ c < 0
  · left
    refine ⟨hn,?_⟩
    by_cases hp : 0 < a ∨ 0 < b ∨ 0 < c
    · exact hp
    · have ha := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hu) (show a ≤ 0 by omega)
      have hb := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hv) (show b ≤ 0 by omega)
      have hc := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hw) (show c ≤ 0 by omega)
      rcases hn with hn|hn|hn
      · have ht := Int.mul_neg_of_pos_of_neg hu hn; omega
      · have ht := Int.mul_neg_of_pos_of_neg hv hn; omega
      · have ht := Int.mul_neg_of_pos_of_neg hw hn; omega
  · right
    have ha : 0 ≤ a := by omega
    have hb : 0 ≤ b := by omega
    have hc : 0 ≤ c := by omega
    refine ⟨ha,hb,hc,?_⟩
    have hpa := Int.mul_nonneg (Int.le_of_lt hu) ha
    have hpb := Int.mul_nonneg (Int.le_of_lt hv) hb
    have hpc := Int.mul_nonneg (Int.le_of_lt hw) hc
    by_cases hI : i = 0
    · simp [hI] at h1 ⊢
      by_cases hne : a = 0
      · exact hne
      · have hh : 1 ≤ a := by omega
        have hm := Int.mul_le_mul_of_nonneg_left hh (Int.le_of_lt hu)
        simp at hm; omega
    · by_cases hJ : i = 1
      · simp [hI,hJ] at h1 ⊢
        by_cases hne : b = 0
        · exact hne
        · have hh : 1 ≤ b := by omega
          have hm := Int.mul_le_mul_of_nonneg_left hh (Int.le_of_lt hv)
          simp at hm; omega
      · simp [hI,hJ] at h1 ⊢
        by_cases hne : c = 0
        · exact hne
        · have hh : 1 ≤ c := by omega
          have hm := Int.mul_le_mul_of_nonneg_left hh (Int.le_of_lt hw)
          simp at hm; omega

theorem actual_large_drop (K x y z u v w : Int) (j i : Nat) (p s : List Nat)
    (hK : 4 ≤ K) (h : cube K x y z) (hj : j < 3) (hi : i < 3)
    (hl : image word j = p ++ i::s)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h0 : 0 ≤ height u v w (coords x y z p).1 (coords x y z p).2.1 (coords x y z p).2.2)
    (h1 : height u v w (coords x y z p).1 (coords x y z p).2.1 (coords x y z p).2.2 < width u v w i) :
    cube (K-1) (coords x y z p).1 (coords x y z p).2.1 (coords x y z p).2.2 :=
  large_drop K x y z p i hK h (actual_literal j hj p s i hl)
    (admissible_mixed _ _ _ i hi (slab_admissible u v w _ _ _ i hu hv hw hi h0 h1))

theorem full_drop_checked (K x y z : Int) (p : List Nat) (i : Nat)
    (hK : 1 ≤ K) (h : cube K x y z) (hi : i < 3) (hl : literal p i)
    (ha : admissible (coords x y z p).1 (coords x y z p).2.1 (coords x y z p).2.2 i)
    (c1 : smallCheck 1 [-1,0,1] = true)
    (c2 : smallCheck 2 [-2,-1,0,1,2] = true)
    (c3 : smallCheck 3 [-3,-2,-1,0,1,2,3] = true) :
    cube (K-1) (coords x y z p).1 (coords x y z p).2.1 (coords x y z p).2.2 := by
  by_cases hk : 4 ≤ K
  · exact large_drop K x y z p i hk h hl (admissible_mixed _ _ _ i hi ha)
  · have hcases : K = 1 ∨ K = 2 ∨ K = 3 := by omega
    rcases hcases with hk1|hk2|hk3
    · subst K
      have hh := h
      unfold cube at hh
      exact small_sound 1 x y z [-1,0,1] c1 (by simp; omega) (by simp; omega) (by simp; omega) p i hl ha
    · subst K
      have hh := h
      unfold cube at hh
      exact small_sound 2 x y z [-2,-1,0,1,2] c2 (by simp; omega) (by simp; omega) (by simp; omega) p i hl ha
    · subst K
      have hh := h
      unfold cube at hh
      exact small_sound 3 x y z [-3,-2,-1,0,1,2,3] c3 (by simp; omega) (by simp; omega) (by simp; omega) p i hl ha

#print axioms actual_large_drop

#print axioms full_drop_checked
def radius (a b c : Int) : Int :=
  max (max (max a (-a)) (max b (-b))) (max c (-c))

theorem radius_cube (a b c : Int) : cube (radius a b c) a b c := by
  unfold cube radius
  omega

theorem cube_radius (K a b c : Int) (h : cube K a b c) : radius a b c ≤ K := by
  unfold cube at h
  unfold radius
  omega

theorem radius_nonnegative (a b c : Int) : 0 ≤ radius a b c := by
  unfold radius
  omega

theorem scaled_radius (K a b c : Int) (h : cube K (5*a) (5*b) (5*c)) :
    5*radius a b c ≤ K := by
  unfold cube at h
  unfold radius
  omega

def vals : List Int := [-3,-2,-1,0,1,2,3]
def near (x y z : Int) : Prop :=
  -3 ≤ 60*x+28*y+41*z ∧ 60*x+28*y+41*z ≤ 63 ∧
  -3 ≤ 41*x+19*y+28*z ∧ 41*x+19*y+28*z ≤ 44 ∧
  -3 ≤ 28*x+13*y+19*z ∧ 28*x+13*y+19*z ≤ 31
instance (x y z : Int) : Decidable (near x y z) := by unfold near; infer_instance

def candidateList : List (Int × Int × Int) :=
  (vals.flatMap fun x => vals.flatMap fun y => vals.map fun z => (x,y,z)).filter
    (fun (x,y,z) => decide (near x y z))
def candidateCheck (xs : List (Int × Int × Int)) : Bool :=
  xs.all fun (x,y,z) => checkPoint (max 1 (radius x y z)) x y z

def prefixBox (a b c : Int) : Prop := 0 ≤ a ∧ a ≤ 60 ∧ 0 ≤ b ∧ b ≤ 41 ∧ 0 ≤ c ∧ c ≤ 28
instance (a b c : Int) : Decidable (prefixBox a b c) := by unfold prefixBox; infer_instance
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem prefix_box_check : fastCompact.all (fun (a,b,c,_) => decide (prefixBox a b c)) = true := by decide

theorem literal_prefixBox (p : List Nat) (i : Nat) (hl : literal p i) :
    prefixBox (count p 0) (count p 1) (count p 2) := by
  have h := prefix_box_check
  rw [fast_eq] at h
  exact of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_map.mpr ⟨(p,i),literal_table p i hl,rfl⟩))

theorem small_from_candidates (K x y z : Int) (p : List Nat) (i : Nat)
    (hK : 1 ≤ K ∧ K ≤ 3) (hx : cube K x y z) (hi : i < 3) (hl : literal p i)
    (ha : admissible (coords x y z p).1 (coords x y z p).2.1 (coords x y z p).2.2 i)
    (hc : candidateCheck candidateList = true) :
    cube (K-1) (coords x y z p).1 (coords x y z p).2.1 (coords x y z p).2.2 := by
  have hp := block_bound K x y z p i hx hl (admissible_mixed _ _ _ i hi ha)
  have hy : cube 3 (coords x y z p).1 (coords x y z p).2.1 (coords x y z p).2.2 := by
    unfold cube
    dsimp [coords] at hp ⊢
    omega
  have hbox := literal_prefixBox p i hl
  have hnear : near x y z := by
    unfold near
    unfold prefixBox at hbox
    unfold cube coords at hy
    dsimp at hy
    omega
  have hh := hx
  unfold cube at hh
  have hxm : x ∈ vals := by simp [vals]; omega
  have hym : y ∈ vals := by simp [vals]; omega
  have hzm : z ∈ vals := by simp [vals]; omega
  have hm : (x,y,z) ∈ candidateList := by
    unfold candidateList
    apply List.mem_filter.mpr
    refine ⟨?_,by simpa using hnear⟩
    exact List.mem_flatMap.mpr ⟨x,hxm,List.mem_flatMap.mpr ⟨y,hym,List.mem_map.mpr ⟨z,hzm,rfl⟩⟩⟩
  have h := List.all_eq_true.mp hc (x,y,z) hm
  change checkPoint (max 1 (radius x y z)) x y z = true at h
  unfold checkPoint at h
  rw [fast_eq] at h
  have he : (count p 0,count p 1,count p 2,i) ∈ compact :=
    List.mem_map.mpr ⟨(p,i),literal_table p i hl,rfl⟩
  have hd := (of_decide_eq_true (List.all_eq_true.mp h _ he)) ha
  have hr := cube_radius K x y z hx
  change cube (max 1 (radius x y z)-1) (coords x y z p).1 (coords x y z p).2.1 (coords x y z p).2.2 at hd
  unfold cube at hd ⊢
  omega
#print axioms prefix_box_check
#print axioms literal_prefixBox
#print axioms small_from_candidates
#print axioms radius_cube
#print axioms cube_radius
#print axioms literal_matrix
#print axioms small_sound
#print axioms prefix_complete
#print axioms actual_literal
#print axioms admissible_mixed
#print axioms slab_admissible
#print axioms table_bounds
#print axioms block_bound
#print axioms large_drop

end BrunBlock
