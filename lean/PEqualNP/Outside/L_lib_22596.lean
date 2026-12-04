import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_22596

end PEqualNP.Outside.L_lib_22596

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 16384 in
theorem PEqualNP.Outside.L_lib_22596 :
let edges : List (Nat × Nat) := [(0,14),(0,18),(1,2),(1,4),(1,5),(1,14),(2,15),(2,16),(2,19),(2,20),(3,8),(3,9),(3,11),(4,14),(4,16),(4,17),(6,9),(7,14),(7,15),(8,10),(8,17),(9,11),(9,15),(10,12),(11,12),(11,20),(12,13),(12,16),(13,18),(14,16),(15,16),(16,18)]; let x : List Nat := [1,2,0,0,1,1,0,2,2,2,1,1,0,1,0,1,2,0,0,2,2]; let verts := List.range 21; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 2 0 19; let middle := swap x 2 0 first; let second := reach edges x 2 0 3; let oldOther := swap x 2 0 second; let aug := (19,3) :: edges; let both := reach aug x 2 0 19; let other := reach aug x 2 0 3; let post := swap x 2 0 both; proper edges x = true ∧ first = [1,2,7,12,14,16,18,19,20] ∧ second = [3,6,8,9,17] ∧ middle ≠ oldOther ∧ proper edges middle = true ∧ proper edges oldOther = true ∧ proper aug x = true ∧ proper aug middle = false ∧ proper aug oldOther = false ∧ both = [1,2,3,6,7,8,9,12,14,16,17,18,19,20] ∧ other = both ∧ post = [1,0,2,2,1,1,2,0,0,0,1,1,2,1,2,1,0,2,2,0,0] ∧ proper aug post = true := by
  decide +kernel
