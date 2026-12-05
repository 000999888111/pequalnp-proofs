import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_22532

end PEqualNP.Outside.L_lib_22532

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 16384 in
theorem PEqualNP.Outside.L_lib_22532 :
let edges : List (Nat × Nat) := [(0,2),(0,3),(0,5),(0,6),(0,8),(0,9),(0,10),(0,11),(0,13),(0,16),(0,17),(1,2),(1,3),(1,4),(1,6),(1,7),(1,8),(1,9),(1,11),(1,13),(1,16),(1,17),(2,7),(2,9),(2,12),(2,14),(2,18),(2,19),(3,13),(3,19),(4,6),(4,8),(4,12),(4,14),(4,16),(5,9),(5,12),(5,14),(5,15),(6,10),(6,11),(6,13),(6,19),(7,13),(8,11),(9,11),(9,13),(9,19),(10,12),(10,14),(10,16),(10,18),(11,12),(11,15),(11,18),(12,13),(12,14),(12,17),(13,15),(13,18),(13,19),(14,18),(15,17),(15,18),(16,17),(16,19),(17,19)]; let x : List Nat := [0,0,2,1,2,2,1,1,1,1,2,2,0,2,1,1,1,2,0,0]; let verts := List.range 20; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 1 0 15; let middle := swap x 1 0 first; proper edges x = true ∧ first = [12,14,15,18] ∧ middle = [0,0,2,1,2,2,1,1,1,1,2,2,1,2,0,0,1,2,1,0] ∧ proper edges middle = true := by
  decide +kernel
