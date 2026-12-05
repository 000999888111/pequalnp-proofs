import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_lib_22426 : (let edges : List (Nat × Nat) := [(0,12),(0,13),(0,14),(0,17),(1,5),(1,14),(1,15),(1,17),(2,4),(2,7),(2,8),(2,11),(2,14),(2,17),(3,5),(3,9),(3,15),(3,16),(3,19),(4,8),(4,9),(4,17),(4,19),(5,7),(5,10),(5,14),(5,16),(5,17),(5,18),(6,7),(6,8),(6,10),(6,12),(6,16),(6,18),(7,10),(7,13),(7,18),(7,19),(8,9),(8,10),(8,11),(8,13),(9,12),(9,14),(9,17),(10,13),(10,14),(10,15),(10,17),(11,12),(11,14),(11,17),(11,19),(12,13),(12,16),(13,16),(14,16),(15,17),(15,18),(16,17)]; let x : List Nat := [0,0,1,2,0,1,1,2,2,1,0,0,2,1,2,1,0,2,0,1]; let verts := List.range 20; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 1 0 19; let middle := swap x 1 0 first; proper edges x = true ∧ first = [2,4,9,11,19] ∧ middle = [0,0,0,2,1,1,1,2,2,0,0,1,2,1,2,1,0,2,0,0] ∧ proper edges middle = true) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
