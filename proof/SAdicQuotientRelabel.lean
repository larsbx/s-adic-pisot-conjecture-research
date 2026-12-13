import SAdicQuotient

namespace SAdicQuotient

open SAdicMass (pos neg)

/-- The common literal incidence column is preserved under any injective
    relabeling, not just a selected transposition. -/
def matrixOn {α : Type} [DecidableEq α]
    (labels order : List α) (v : α → Int) (i : α) : Int :=
  (labels.map fun j => v j * ((blockWord order j).count i : Int)).sum

theorem int_sum_perm {xs ys : List Int} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap a b l => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem matrixOn_relabel {α β : Type} [DecidableEq α] [DecidableEq β]
    (p : α → β) (inj : ∀ x y, p x = p y ↔ x = y)
    (labels : List α) (labels' : List β) (order : List α)
    (v : α → Int) (v' : β → Int) (hv : ∀ j ∈ labels, v' (p j) = v j)
    (hp : (labels.map p).Perm labels') (i : α) :
    matrixOn labels' (order.map p) v' (p i) = matrixOn labels order v i := by
  unfold matrixOn
  let f : β → Int := fun j => v' j * ((blockWord (order.map p) j).count (p i) : Int)
  have hh := int_sum_perm (hp.map f)
  change ((labels.map p).map f).sum = (labels'.map f).sum at hh
  rw [← hh,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  simp only [Function.comp_apply,f,hv j hj,← block_relabel p inj,parikh_relabel p inj]

theorem ancestor_get (d : Nat) (order : List Nat) (x : List Int) (p : List Nat)
    (i k : Nat) (hk : k < d) :
    (ancestor d order x p i).1.getD k 0 =
      matrixCoord d order x k - (p.count k : Int) := by
  unfold ancestor
  have hb : k < ((List.range d).map fun k => matrixCoord d order x k - (p.count k : Int)).length := by
    simpa using hk
  rw [← List.getElem_eq_getD 0 (h := hb)]
  simp

theorem ancestor_length (d : Nat) (order : List Nat) (x : List Int) (p : List Nat) (i : Nat) :
    (ancestor d order x p i).1.length = d := by simp [ancestor]

theorem sorted_perm {xs ys : List Int} (h : xs.Perm ys) :
    xs.mergeSort = ys.mergeSort := by
  have hs : ∀ l : List Int, (l.mergeSort).Pairwise (fun a b => a ≤ b) := by
    intro l
    have hh := List.pairwise_mergeSort (le := fun a b : Int => decide (a ≤ b))
      (by intro a b c hab hbc; simp at *; omega)
      (by intro a b; simp; omega) l
    exact hh.imp (by intro a b h; simpa using h)
  apply List.Perm.eq_of_pairwise (le := fun a b : Int => a ≤ b)
  · intro a b _ _ hab hba
    omega
  · exact hs xs
  · exact hs ys
  · exact (List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm)

def orbitOn {α : Type} [DecidableEq α] (labels : List α) (v : α → Int) (j : α) :
    List Int := v j :: ((labels.filter (fun i => i != j)).map v).mergeSort

theorem rest_relabel {α β : Type} [DecidableEq α] [DecidableEq β]
    (p : α → β) (inj : ∀ x y, p x = p y ↔ x = y)
    (labels : List α) (v : α → Int) (v' : β → Int) (hv : ∀ j ∈ labels, v' (p j) = v j)
    (j : α) :
    ((labels.map p).filter (fun i => i != p j)).map v' =
      (labels.filter (fun i => i != j)).map v := by
  induction labels with
  | nil => rfl
  | cons a labels ih =>
    have ht := ih (fun k hk => hv k (by simp [hk]))
    by_cases h : a = j
    · subst a
      simp [ht]
    · have hn : p a ≠ p j := fun e => h ((inj a j).mp e)
      simp [h,hn,ht,hv a (by simp)]

theorem orbitOn_relabel {α β : Type} [DecidableEq α] [DecidableEq β]
    (p : α → β) (inj : ∀ x y, p x = p y ↔ x = y)
    (labels : List α) (labels' : List β) (v : α → Int) (v' : β → Int)
    (hv : ∀ j ∈ labels, v' (p j) = v j) (hp : (labels.map p).Perm labels') (j : α) (hj : j ∈ labels) :
    orbitOn labels' v' (p j) = orbitOn labels v j := by
  unfold orbitOn
  rw [hv j hj]
  congr 1
  apply sorted_perm
  have hh := (hp.filter (fun i => i != p j)).map v'
  rw [rest_relabel p inj labels v v' hv j] at hh
  exact hh.symm

theorem raw_orbit_eq (f : Face) :
    orbit f = orbitOn (List.range f.1.length) (fun j => f.1.getD j 0) f.2 := rfl

/-- Both endpoint keys of a relabeled literal transition agree, once its
    coordinate list is reindexed by the same alphabet permutation. -/
theorem ancestor_relabel_coord (d : Nat) (p : Nat → Nat)
    (inj : ∀ x y, p x = p y ↔ x = y)
    (hp : ((List.range d).map p).Perm (List.range d))
    (order pre : List Nat) (x x' : List Int)
    (hx : ∀ j, j < d → x'.getD (p j) 0 = x.getD j 0)
    (i k : Nat) (hk : k < d) :
    (ancestor d (order.map p) x' (pre.map p) (p i)).1.getD (p k) 0 =
      (ancestor d order x pre i).1.getD k 0 := by
  have hpk : p k < d := List.mem_range.mp (hp.subset
    (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩))
  calc
    (ancestor d (order.map p) x' (pre.map p) (p i)).1.getD (p k) 0 =
      matrixCoord d (order.map p) x' (p k) - ((pre.map p).count (p k) : Int) :=
        ancestor_get d (order.map p) x' (pre.map p) (p i) (p k) hpk
    _ = matrixCoord d order x k - (pre.count k : Int) := by
      rw [parikh_relabel p inj]
      exact congrArg (fun u : Int => u - (pre.count k : Int))
        (matrixOn_relabel p inj (List.range d) (List.range d) order
          (fun j => x.getD j 0) (fun j => x'.getD j 0)
          (fun j hj => hx j (List.mem_range.mp hj)) hp k)
    _ = (ancestor d order x pre i).1.getD k 0 :=
      (ancestor_get d order x pre i k hk).symm




theorem vector_values (x : List Int) :
    (List.range x.length).map (fun j => x.getD j 0) = x := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp [List.getElem?_eq_getElem h2]

theorem vector_perm (d : Nat) (p : Nat → Nat)
    (hp : ((List.range d).map p).Perm (List.range d))
    (x x' : List Int) (hl : x.length = d) (hl' : x'.length = d)
    (hx : ∀ j, j < d → x'.getD (p j) 0 = x.getD j 0) :
    x.Perm x' := by
  have h := hp.map (fun j => x'.getD j 0)
  rw [List.map_map] at h
  have hm : (List.range d).map (fun j => x'.getD (p j) 0) =
      (List.range d).map (fun j => x.getD j 0) :=
    List.map_congr_left (fun j hj => hx j (List.mem_range.mp hj))
  change ((List.range d).map (fun j => x'.getD (p j) 0)).Perm
    ((List.range d).map (fun j => x'.getD j 0)) at h
  rw [hm,← hl,vector_values,hl,← hl',vector_values] at h
  exact h

theorem mass_perm {x y : List Int} (h : x.Perm y) :
    pMass x = pMass y ∧ nMass x = nMass y := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ ih => simp [pMass,nMass,ih.1,ih.2]
  | swap a b l =>
    simp only [pMass,nMass]
    constructor <;> omega
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1,ih₁.2.trans ih₂.2⟩

theorem supported_relabel (B : Int) (d : Nat) (p : Nat → Nat)
    (hp : ((List.range d).map p).Perm (List.range d))
    (x x' : List Int) (hl' : x'.length = d)
    (hx : ∀ j, j < d → x'.getD (p j) 0 = x.getD j 0) (j : Nat)
    (h : supported B d (x,j)) : supported B d (x',p j) := by
  rcases h with ⟨hl,hj,hm,hs⟩
  have hpj : p j < d := List.mem_range.mp (hp.subset
    (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩))
  have mm := mass_perm (vector_perm d p hp x x' hl hl' hx)
  refine ⟨hl',hpj,?_,?_⟩
  · rw [← mm.1,← mm.2]; exact hm
  · unfold slab at *
    rw [← mm.1,← mm.2,hx j hj]
    exact hs

theorem raw_orbit_relabel (d : Nat) (p : Nat → Nat)
    (inj : ∀ x y, p x = p y ↔ x = y)
    (hp : ((List.range d).map p).Perm (List.range d))
    (x x' : List Int) (hl : x.length = d) (hl' : x'.length = d)
    (hx : ∀ j, j < d → x'.getD (p j) 0 = x.getD j 0)
    (j : Nat) (hj : j < d) :
    orbit (x',p j) = orbit (x,j) := by
  simp only [raw_orbit_eq,hl,hl']
  exact orbitOn_relabel p inj (List.range d) (List.range d)
    (fun j => x.getD j 0) (fun j => x'.getD j 0)
    (fun j hj => hx j (List.mem_range.mp hj)) hp j (List.mem_range.mpr hj)

/-- Relabeling a block to the standard order preserves both actual edge
    keys; the target is formed from the mapped literal prefix, never an
    arbitrary Parikh column. -/
theorem relabeled_edge_coverage (B : Int) (d : Nat) (p : Nat → Nat)
    (inj : ∀ x y, p x = p y ↔ x = y)
    (hp : ((List.range d).map p).Perm (List.range d))
    (order pre suffix : List Nat) (x x' : List Int) (j i : Nat)
    (hl' : x'.length = d)
    (hx : ∀ k, k < d → x'.getD (p k) 0 = x.getD k 0)
    (hs : supported B d (x,j))
    (hd : supported B d (ancestor d order x pre i))
    (hw : blockWord order j = pre ++ i::suffix) :
    (orbit (x,j),orbit (ancestor d order x pre i)) ∈
      quotientEdges B d (order.map p) := by
  let dst := ancestor d order x pre i
  let dst' := ancestor d (order.map p) x' (pre.map p) (p i)
  have hv : ∀ k, k < d → dst'.1.getD (p k) 0 = dst.1.getD k 0 :=
    fun k hk => ancestor_relabel_coord d p inj hp order pre x x' hx i k hk
  have hsrc := supported_relabel B d p hp x x' hl' hx j hs
  have hdst : supported B d dst' := by
    exact supported_relabel B d p hp dst.1 dst'.1
      (ancestor_length _ _ _ _ _) hv i hd
  have hw' : blockWord (order.map p) (p j) = pre.map p ++ p i :: suffix.map p := by
    rw [← block_relabel p inj,hw,List.map_append,List.map_cons]
  have he := literal_quotient_edge B d (order.map p) (x',p j) dst'
    (pre.map p) (suffix.map p) (p i) hsrc hdst hw' rfl
  have he1 := raw_orbit_relabel d p inj hp x x' hs.1 hl' hx j hs.2.1
  have he2 : orbit dst' = orbit dst :=
    raw_orbit_relabel d p inj hp dst.1 dst'.1 hd.1 hdst.1 hv i hd.2.1
  rw [he1,he2] at he
  exact he

end SAdicQuotient

#print axioms SAdicQuotient.int_sum_perm
#print axioms SAdicQuotient.matrixOn_relabel
#print axioms SAdicQuotient.ancestor_get
#print axioms SAdicQuotient.ancestor_length
#print axioms SAdicQuotient.sorted_perm
#print axioms SAdicQuotient.rest_relabel
#print axioms SAdicQuotient.orbitOn_relabel
#print axioms SAdicQuotient.raw_orbit_eq
#print axioms SAdicQuotient.ancestor_relabel_coord
#print axioms SAdicQuotient.vector_values
#print axioms SAdicQuotient.vector_perm
#print axioms SAdicQuotient.mass_perm
#print axioms SAdicQuotient.supported_relabel
#print axioms SAdicQuotient.raw_orbit_relabel
#print axioms SAdicQuotient.relabeled_edge_coverage
