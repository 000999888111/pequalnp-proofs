import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_22552 : (let edges : List (Nat × Nat) := [(0,2),(0,7),(0,9),(0,11),(0,19),(1,3),(1,8),(1,11),(1,13),(1,15),(1,16),(1,19),(2,10),(2,16),(3,17),(4,14),(4,15),(5,8),(5,16),(5,19),(6,16),(7,10),(7,11),(7,18),(8,11),(8,12),(8,17),(8,19),(9,10),(9,11),(10,19),(11,14),(11,16),(12,14),(13,17),(16,19),(17,19)]; let x : List Nat := [2,0,1,2,0,0,0,0,2,0,2,1,1,2,2,2,2,0,2,1]; let verts := List.range 20; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 0 2 7; let middle := swap x 0 2 first; proper edges x = true ∧ first = [0,7,9,10,18] ∧ middle = [0,0,1,2,0,0,0,2,2,2,0,1,1,2,2,2,2,0,0,1] ∧ proper edges middle = true) := by
  dsimp only
  decide +kernel
