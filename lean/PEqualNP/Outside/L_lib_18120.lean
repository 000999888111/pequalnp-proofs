import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_18120

end PEqualNP.Outside.L_lib_18120

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 16384 in
theorem PEqualNP.Outside.L_lib_18120 :
let edges : List (Nat × Nat) := [(0,3),(0,7),(0,12),(1,9),(1,10),(2,5),(2,9),(2,12),(3,7),(3,9),(3,11),(4,10),(4,11),(4,12),(5,6),(5,12),(6,7),(6,11),(7,10),(7,12),(8,9),(8,12)]; let x : List Nat := [0,0,0,1,0,2,1,2,0,2,1,2,1]; let verts := List.range 13; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 1 2 12; let middle := swap x 1 2 first; proper edges x = true ∧ first = [3,5,6,7,9,10,11,12] ∧ middle = [0,0,0,2,0,1,2,1,0,1,2,1,2] ∧ proper edges middle = true := by
  decide +kernel
