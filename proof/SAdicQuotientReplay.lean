import SAdicQuotientRank

open SAdicQuotient

/-- Non-authoritative executable proof-plane replay. The producer uses
    bounded longest-strict-path relaxation, independently of the canonical
    erosion count routine. The formal checker regenerates the entire graph. -/
def replay (d : Nat) : IO Unit := do
  let B : Int := if d = 4 then 4 else 8
  let K := if d = 4 then 6 else 9
  let order := List.range d
  let z := List.replicate d (0 : Int)
  let fs := faces B d
  let es := quotientEdges B d order
  let mut ranks : Std.HashMap Key Nat := {}
  for f in fs do
    ranks := ranks.insert (orbit f) 0
  let numStates := fs.length
  let numOrbits := ranks.size
  let numEdges := es.length
  for _ in List.range K do
    let mut next := ranks
    for (u,v) in es do
      if u != z && v != z then
        match ranks[u]?, ranks[v]? with
        | some ru, some rv =>
          next := next.insert u (max (next[u]?.getD ru) (rv+1))
        | _, _ => throw (IO.userError "edge outside support")
    ranks := next
  let counts := (List.range (K+1)).map fun t =>
    (ranks.toList.filter fun (v,n) => v != z && n >= t).length
  let expected := if d = 4 then
    (16976,869,7362,[868,553,537,489,354,69,0])
    else (2429225,26805,892409,[26804,14528,14356,14324,14240,13900,12004,5111,362,0])
  let receipt := (numStates,numOrbits,numEdges,counts)
  if receipt != expected then
    throw (IO.userError s!"unexpected carrier receipt: {repr receipt}")
  if !(checkCarrier B d order K (fun v => ranks[v]?)) then
    throw (IO.userError "rank table rejected by complete checker")
  IO.println s!"AR{d} rank replay accepted: {repr receipt}"

def main (args : List String) : IO Unit := do
  if checkCarrier 0 1 [0] 1 (fun _ => none) then
    throw (IO.userError "missing support accepted")
  if !(checkCarrier 0 1 [0] 1 (fun _ => some 0)) then
    throw (IO.userError "valid singleton support rejected")
  match args with
  | ["4"] => replay 4
  | ["5"] => replay 5
  | _ => throw (IO.userError "expected 4 or 5")
