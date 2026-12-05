import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_lib_22995 : (let edges : List (Nat × Nat) := [(0,5),(0,6),(0,13),(0,16),(1,6),(1,13),(1,15),(2,10),(2,13),(3,4),(3,7),(3,12),(3,17),(4,15),(4,18),(6,11),(7,11),(7,12),(7,18),(8,9),(8,18),(9,10),(9,13),(10,12),(10,14),(12,14),(15,16),(15,19),(17,18),(18,19)]; let x : List Nat := [0,1,0,0,1,1,2,1,2,0,1,0,2,2,0,0,1,1,0,1]; let verts := List.range 20; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 1 0 4; let middle := swap x 1 0 first; proper edges x = true ∧ first = [0,1,3,4,5,7,11,15,16,17,18,19] ∧ middle = [1,0,0,1,0,0,2,0,2,0,1,1,2,2,0,1,0,0,1,0] ∧ proper edges middle = true) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
