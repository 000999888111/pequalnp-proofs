import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_22493 : (let edges : List (Nat × Nat) := [(0,2),(0,6),(1,4),(1,6),(1,10),(1,15),(1,19),(2,11),(2,15),(2,16),(3,10),(3,13),(3,14),(4,7),(5,6),(5,7),(5,12),(5,15),(7,19),(8,12),(9,19),(12,15),(12,18),(13,19),(14,15),(14,16),(14,17),(15,16)]; let x : List Nat := [1,0,0,1,2,1,2,0,2,2,2,1,0,2,0,2,1,1,1,1]; let verts := List.range 20; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 1 0 19; let middle := swap x 1 0 first; proper edges x = true ∧ first = [1,5,7,12,18,19] ∧ middle = [1,1,0,1,2,0,2,1,2,2,2,1,1,2,0,2,1,1,0,0] ∧ proper edges middle = true) := by
  dsimp only
  decide +kernel
