import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_lib_22471 : (let edges : List (Nat × Nat) := [(0,5),(0,6),(0,15),(1,2),(1,4),(1,5),(1,6),(1,18),(1,19),(2,3),(2,4),(2,15),(2,16),(2,19),(3,5),(3,6),(3,16),(3,19),(4,8),(4,12),(4,13),(4,17),(5,6),(5,8),(5,10),(5,13),(5,14),(5,17),(6,15),(6,18),(6,19),(7,11),(7,14),(7,18),(7,19),(8,13),(8,14),(8,15),(9,10),(9,15),(9,16),(9,17),(10,11),(10,15),(11,16),(11,17),(12,16),(12,17),(12,19),(13,16),(13,17),(13,18),(14,15),(14,16),(14,17),(14,19)]; let x : List Nat := [2,2,0,2,1,1,0,0,0,2,0,2,2,2,2,1,1,0,1,1]; let verts := List.range 20; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 0 2 2; let middle := swap x 0 2 first; proper edges x = true ∧ first = [0,1,2,3,6] ∧ middle = [0,0,2,0,1,1,2,0,0,2,0,2,2,2,2,1,1,0,1,1] ∧ proper edges middle = true) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
