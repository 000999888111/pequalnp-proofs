import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_lib_22508 : (let edges : List (Nat × Nat) := [(0,2),(0,3),(0,11),(0,13),(1,9),(1,12),(1,19),(2,11),(2,12),(2,18),(3,6),(3,7),(4,5),(4,16),(4,19),(5,7),(5,12),(5,16),(6,7),(6,8),(6,9),(6,12),(6,13),(6,15),(6,19),(7,9),(7,11),(7,13),(7,14),(7,15),(8,14),(8,18),(9,17),(10,19),(11,12),(11,16),(11,17),(12,14),(12,19),(13,14),(14,19),(15,17),(17,18)]; let x : List Nat := [1,2,2,0,1,0,2,1,1,0,1,0,1,0,2,0,2,1,0,0]; let verts := List.range 20; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 0 2 11; let middle := swap x 0 2 first; proper edges x = true ∧ first = [2,5,11,16,18] ∧ middle = [1,2,0,0,1,2,2,1,1,0,1,2,1,0,2,0,0,1,2,0] ∧ proper edges middle = true) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
