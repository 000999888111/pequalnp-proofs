import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_18262

end PEqualNP.Outside.L_lib_18262

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 16384 in
theorem PEqualNP.Outside.L_lib_18262 :
let edges : List (Nat × Nat) := [(0,1),(0,2),(0,12),(1,3),(1,10),(2,3),(2,6),(2,7),(2,8),(3,9),(3,11),(4,7),(4,12),(5,7),(5,8),(5,9),(6,9),(7,9),(7,10),(7,11),(8,10),(9,11),(9,12),(10,11),(10,12)]; let x : List Nat := [0,1,2,0,2,1,0,0,0,2,2,1,1]; let verts := List.range 13; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 2 1 9; let middle := swap x 2 1 first; proper edges x = true ∧ first = [1,4,5,9,10,11,12] ∧ middle = [0,2,2,0,1,2,0,0,0,1,1,2,2] ∧ proper edges middle = true := by
  decide +kernel
