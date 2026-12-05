import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_22542 : (let edges : List (Nat × Nat) := [(0,10),(0,11),(0,15),(1,18),(1,19),(2,6),(2,14),(3,6),(3,19),(4,7),(4,13),(4,18),(5,15),(5,18),(6,16),(7,12),(7,19),(8,10),(8,14),(9,15),(10,14),(11,14),(12,16),(13,16),(16,19),(17,19),(18,19)]; let x : List Nat := [2,2,2,2,0,2,0,2,2,1,0,0,0,2,1,0,1,2,1,0]; let verts := List.range 20; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 0 2 12; let middle := swap x 0 2 first; proper edges x = true ∧ first = [1,2,3,4,6,7,12,13,17,19] ∧ middle = [2,0,0,0,2,2,2,0,2,1,0,0,2,0,1,0,1,0,1,2] ∧ proper edges middle = true) := by
  decide +kernel
