import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_22421

end PEqualNP.Outside.L_lib_22421

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 16384 in
theorem PEqualNP.Outside.L_lib_22421 :
let edges : List (Nat × Nat) := [(0,4),(0,7),(0,10),(0,14),(0,16),(0,18),(1,2),(1,3),(1,4),(1,5),(1,16),(1,18),(2,6),(2,8),(2,11),(3,7),(3,9),(3,10),(3,14),(3,16),(3,19),(4,13),(4,19),(5,15),(5,16),(5,18),(6,7),(6,8),(6,9),(6,12),(6,14),(6,18),(6,19),(7,9),(7,11),(7,17),(8,12),(8,13),(8,16),(9,10),(9,11),(9,13),(9,15),(10,17),(11,12),(11,14),(11,18),(13,14),(13,16),(13,17),(13,18),(13,19),(14,17),(15,17),(16,19),(18,19)]; let x : List Nat := [1,0,2,1,2,1,1,0,0,2,0,1,2,1,0,0,2,2,2,0]; let verts := List.range 20; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 2 0 9; let middle := swap x 2 0 first; proper edges x = true ∧ first = [7,9,10,14,15,17] ∧ middle = [1,0,2,1,2,1,1,2,0,0,2,1,2,1,2,2,2,0,2,0] ∧ proper edges middle = true := by
  decide +kernel
