import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_22479

end PEqualNP.Outside.L_lib_22479

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 16384 in
theorem PEqualNP.Outside.L_lib_22479 :
let edges : List (Nat × Nat) := [(0,1),(0,6),(0,10),(0,11),(0,12),(0,14),(0,15),(0,16),(0,18),(0,19),(1,2),(1,3),(1,4),(1,12),(2,3),(2,6),(2,11),(2,12),(2,14),(2,17),(2,18),(2,19),(3,4),(3,13),(3,18),(3,19),(4,6),(4,10),(4,12),(4,13),(4,15),(4,16),(5,9),(5,10),(5,13),(5,15),(5,18),(5,19),(6,7),(6,8),(6,9),(6,14),(7,9),(7,13),(7,15),(7,18),(8,9),(8,10),(8,12),(8,13),(8,14),(8,16),(8,18),(8,19),(9,13),(9,18),(9,19),(10,11),(10,16),(12,13),(12,18),(14,17),(14,19),(15,16)]; let x : List Nat := [2,0,2,1,2,2,0,2,2,1,1,0,1,0,1,1,0,0,0,0]; let verts := List.range 20; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 1 0 9; let middle := swap x 1 0 first; proper edges x = true ∧ first = [1,3,6,9,12,13,14,17,18,19] ∧ middle = [2,1,2,0,2,2,1,2,2,0,1,0,0,1,0,1,0,1,1,1] ∧ proper edges middle = true := by
  decide +kernel
