import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_22439 : (let edges : List (Nat × Nat) := [(0,4),(0,7),(1,11),(1,12),(1,13),(1,15),(1,19),(2,6),(2,7),(2,10),(2,14),(3,8),(3,19),(5,8),(6,17),(9,12),(9,13),(9,17),(10,18),(11,15),(12,16),(14,17),(14,18),(17,19)]; let x : List Nat := [0,0,0,0,1,1,2,2,2,0,1,1,2,2,2,2,1,1,0,2]; let verts := List.range 20; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 0 2 2; let middle := swap x 0 2 first; proper edges x = true ∧ first = [0,2,6,7,14,18] ∧ middle = [2,0,2,0,1,1,0,0,2,0,1,1,2,2,0,2,1,1,2,2] ∧ proper edges middle = true) := by
  dsimp only
  decide +kernel
