import SAdicQuotient

namespace SAdicQuotient

abbrev Key := List Int
abbrev RankTable := Key → Option Nat

def rankValue (r : RankTable) (v : Key) : Nat := (r v).getD 0

def checkVertex (K : Nat) (r : RankTable) (v : Key) : Bool :=
  match r v with
  | none => false
  | some n => decide (n < K)

theorem checkVertex_sound (K : Nat) (r : RankTable) (v : Key)
    (h : checkVertex K r v = true) : ∃ n, r v = some n ∧ n < K := by
  unfold checkVertex at h
  cases hr : r v with
  | none => simp [hr] at h
  | some n => exact ⟨n,rfl,by simpa [hr] using h⟩

def checkEdge (z : Key) (K : Nat) (r : RankTable) (e : Key × Key) : Bool :=
  checkVertex K r e.1 && checkVertex K r e.2 &&
    (if e.1 = z then decide (e.2 = z)
     else decide (e.2 = z ∨ rankValue r e.2 < rankValue r e.1))

theorem checkEdge_sound (z : Key) (K : Nat) (r : RankTable) (u v : Key)
    (h : checkEdge z K r (u,v) = true) :
    (u = z → v = z) ∧
    (u ≠ z → v ≠ z → rankValue r v < rankValue r u) := by
  simp only [checkEdge,Bool.and_eq_true,Prod.fst,Prod.snd] at h
  have h' := h.2
  by_cases hu : u = z
  · simp [hu] at h'
    exact ⟨fun _ => h',fun hn => False.elim (hn hu)⟩
  · simp [hu] at h'
    refine ⟨fun hh => False.elim (hu hh),fun _ hv => ?_⟩
    exact h'.resolve_left hv

/-- The table is untrusted input. The checker enumerates all supported raw
    representatives and all literal edges itself, not an edge list provided
    by the producer. Every vertex and endpoint must have a bounded rank. -/
def checkCarrier (B : Int) (d : Nat) (order : List Nat) (K : Nat)
    (r : RankTable) : Bool :=
  let z := List.replicate d (0 : Int)
  let vs := (faces B d).map orbit
  vs.contains z && vs.all (checkVertex K r) &&
    (quotientEdges B d order).all (checkEdge z K r)

theorem checked_capture (B : Int) (d : Nat) (order : List Nat) (K : Nat)
    (r : RankTable) (a : Nat → Key) (x : Face)
    (h : checkCarrier B d order K r = true) (hx : supported B d x)
    (ha : a 0 = orbit x)
    (edges : ∀ t, (a t,a (t+1)) ∈ quotientEdges B d order) :
    a K = List.replicate d 0 := by
  simp only [checkCarrier,Bool.and_eq_true,List.all_eq_true] at h
  have hm : orbit x ∈ (faces B d).map orbit :=
    List.mem_map.mpr ⟨x,(faces_iff B d x).mpr hx,rfl⟩
  have hv := checkVertex_sound K r (orbit x) (h.1.2 _ hm)
  obtain ⟨n,hn,hK⟩ := hv
  have hb : rankValue r (a 0) < K := by
    rw [ha]
    simpa [rankValue,hn] using hK
  have he := fun t => checkEdge_sound (List.replicate d 0) K r
    (a t) (a (t+1)) (h.2 _ (edges t))
  exact SAdicCarrier.bounded_rank_capture a (List.replicate d 0)
    (rankValue r) K hb (fun t => (he t).1) (fun t => (he t).2)

/-- Small exact controls; both half-open ends are different, missing ranks
    cannot be accepted, and strict loops cannot masquerade as certificates. -/
example : supported 4 4 ([0,0,0,0],0) := by decide
example : ¬ supported 4 4 ([1,0,0,0],0) := by decide
example : ¬ supported 4 4 ([-1,0,0,0],0) := by decide
example : checkVertex 6 (fun _ => none) [0,0,0,0] = false := by decide
example : checkEdge [0] 6 (fun _ => some 1) ([1],[1]) = false := by decide
example : checkEdge [0] 6 (fun _ => some 1) ([0],[1]) = false := by decide
example : checkEdge [0] 6 (fun k => if k = [1] then some 1 else some 0) ([1],[0]) = true := by decide

end SAdicQuotient

#print axioms SAdicQuotient.checkVertex_sound
#print axioms SAdicQuotient.checkEdge_sound
#print axioms SAdicQuotient.checked_capture
