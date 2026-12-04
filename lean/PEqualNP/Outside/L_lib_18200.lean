import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_18200 : (let edges : List (Nat × Nat) := [(0,1),(0,3),(0,6),(0,8),(0,10),(0,11),(1,2),(1,7),(1,8),(1,9),(2,6),(2,9),(2,12),(3,5),(3,8),(3,10),(3,11),(4,8),(4,9),(4,11),(5,11),(5,12),(6,7),(6,8),(7,10),(7,11),(8,12),(9,10),(9,12),(11,12)]; let x : List Nat := [2,0,1,0,0,2,0,2,1,2,1,1,0]; let verts := List.range 13; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 0 2 4; let middle := swap x 0 2 first; proper edges x = true ∧ first = [0,1,3,4,5,6,7,9,12] ∧ middle = [0,2,1,2,2,0,2,0,1,0,1,1,2] ∧ proper edges middle = true) := by
  decide +kernel
