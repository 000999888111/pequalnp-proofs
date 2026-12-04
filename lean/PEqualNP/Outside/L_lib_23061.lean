import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_lib_23061 : (let edges : List (Nat × Nat) := [(0,4),(0,7),(0,13),(0,14),(0,18),(1,3),(1,6),(1,11),(1,15),(1,20),(2,3),(2,7),(2,14),(2,18),(3,11),(3,12),(3,13),(4,6),(4,14),(4,18),(5,7),(5,8),(5,11),(5,12),(6,8),(7,16),(8,9),(8,11),(8,15),(8,20),(9,10),(9,12),(9,13),(9,15),(9,17),(9,18),(9,19),(10,16),(10,18),(11,16),(12,15),(12,20),(13,19),(14,16),(15,16),(17,19),(18,19)]; let x : List Nat := [2,0,2,1,1,1,2,0,0,1,2,2,0,0,0,2,1,0,0,2,2]; let verts := List.range 21; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 2 0 0; let middle := swap x 2 0 first; let second := reach edges x 2 0 12; let oldOther := swap x 2 0 second; let aug := (0,12) :: edges; let both := reach aug x 2 0 0; let other := reach aug x 2 0 12; let post := swap x 2 0 both; proper edges x = true ∧ first = [0,2,7,10,13,14,17,18,19] ∧ second = [1,6,8,11,12,15,20] ∧ middle ≠ oldOther ∧ proper edges middle = true ∧ proper edges oldOther = true ∧ proper aug x = true ∧ proper aug middle = false ∧ proper aug oldOther = false ∧ both = [0,1,2,6,7,8,10,11,12,13,14,15,17,18,19,20] ∧ other = both ∧ post = [0,2,0,1,1,1,0,2,2,1,0,0,2,2,2,0,1,2,2,0,0] ∧ proper aug post = true) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
