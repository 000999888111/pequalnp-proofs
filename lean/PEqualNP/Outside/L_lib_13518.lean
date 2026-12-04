import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_13518 : (let edges : List (Nat × Nat) := [(0,3),(0,4),(0,11),(0,12),(1,2),(1,5),(1,12),(2,7),(2,9),(2,11),(2,12),(3,4),(3,5),(3,9),(4,6),(4,7),(5,7),(5,11),(6,9),(6,10),(7,8),(7,9),(7,10),(7,12),(9,10),(9,11),(10,12)]; let x : List Nat := [1,0,1,0,2,2,0,0,1,2,1,0,2]; let verts := List.range 13; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 1 0 8; let middle := swap x 1 0 first; proper edges x = true ∧ first = [0,1,2,3,6,7,8,10,11] ∧ middle = [0,1,0,1,2,2,1,1,0,2,0,1,2] ∧ proper edges middle = true) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
