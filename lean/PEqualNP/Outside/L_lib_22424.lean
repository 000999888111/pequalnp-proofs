import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_22424

end PEqualNP.Outside.L_lib_22424

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 16384 in
theorem PEqualNP.Outside.L_lib_22424 :
let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,5),(0,8),(0,12),(0,16),(0,18),(1,5),(1,8),(1,13),(1,17),(1,19),(2,8),(2,13),(2,18),(3,7),(3,9),(3,10),(3,16),(4,6),(4,8),(4,10),(4,12),(4,14),(5,7),(5,9),(6,7),(6,8),(6,13),(6,16),(7,10),(7,11),(8,9),(8,10),(8,15),(8,19),(9,15),(9,17),(9,18),(9,19),(10,18),(10,19),(11,12),(11,13),(11,14),(11,15),(11,17),(11,19),(12,15),(12,17),(13,15),(13,17),(13,19),(14,17),(14,19),(15,18),(17,18),(18,19)]; let x : List Nat := [2,2,0,0,0,0,2,1,1,2,2,2,1,1,1,0,1,0,1,0]; let verts := List.range 20; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 0 1 4; let middle := swap x 0 1 first; proper edges x = true ∧ first = [2,4,8,12,13,14,15,17,18,19] ∧ middle = [2,2,1,0,1,0,2,1,0,2,2,2,0,0,0,1,1,1,0,1] ∧ proper edges middle = true := by
  decide +kernel
