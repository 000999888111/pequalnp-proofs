import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_lib_22472 : (let edges : List (Nat × Nat) := [(0,7),(0,8),(0,9),(0,10),(0,14),(0,16),(1,5),(1,7),(1,8),(1,10),(1,14),(1,16),(2,5),(2,17),(3,4),(3,6),(3,11),(3,12),(3,13),(3,16),(3,17),(3,18),(3,19),(4,5),(4,13),(4,14),(4,15),(4,18),(5,16),(5,17),(5,18),(5,19),(6,10),(6,12),(6,14),(6,15),(7,8),(7,11),(7,12),(7,13),(8,10),(8,11),(8,14),(8,15),(8,19),(9,19),(10,12),(10,16),(10,19),(11,16),(12,13),(12,15),(12,17),(14,16),(14,18),(15,19),(16,19)]; let x : List Nat := [0,0,1,2,1,2,0,2,1,1,2,0,1,0,2,2,1,0,0,0]; let verts := List.range 20; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 1 0 4; let middle := swap x 1 0 first; proper edges x = true ∧ first = [2,4,6,12,13,17,18] ∧ middle = [0,0,0,2,0,2,1,2,1,1,2,0,0,1,2,2,1,1,1,0] ∧ proper edges middle = true) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
