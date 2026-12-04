import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_lib_23041 : (let edges : List (Nat × Nat) := [(0,5),(0,7),(0,8),(0,17),(1,7),(1,15),(2,3),(2,7),(2,18),(2,20),(3,10),(3,19),(4,10),(5,19),(6,9),(7,11),(8,11),(9,11),(10,16),(10,20),(12,13),(12,19),(13,15),(13,16),(13,20),(14,20),(18,19)]; let x : List Nat := [0,1,1,0,1,1,1,2,2,2,2,0,0,2,2,0,0,2,0,2,0]; let verts := List.range 21; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 2 0 14; let middle := swap x 2 0 first; let second := reach edges x 2 0 11; let oldOther := swap x 2 0 second; let aug := (14,11) :: edges; let both := reach aug x 2 0 14; let other := reach aug x 2 0 11; let post := swap x 2 0 both; proper edges x = true ∧ first = [3,10,12,13,14,15,16,18,19,20] ∧ second = [0,7,8,9,11,17] ∧ middle ≠ oldOther ∧ proper edges middle = true ∧ proper edges oldOther = true ∧ proper aug x = true ∧ proper aug middle = false ∧ proper aug oldOther = false ∧ both = [0,3,7,8,9,10,11,12,13,14,15,16,17,18,19,20] ∧ other = both ∧ post = [2,1,1,2,1,1,1,0,0,0,0,2,2,0,0,2,2,0,2,0,2] ∧ proper aug post = true) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
