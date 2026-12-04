import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_lib_22656 : (let edges : List (Nat × Nat) := [(0,1),(0,2),(0,9),(0,15),(1,9),(1,13),(1,16),(1,17),(2,13),(2,18),(3,6),(4,5),(4,10),(4,17),(5,7),(5,10),(5,14),(5,16),(6,7),(6,8),(6,11),(6,12),(6,15),(7,13),(7,14),(7,20),(8,10),(8,17),(8,19),(8,20),(9,11),(9,17),(9,19),(10,11),(10,20),(11,19),(12,13),(12,15),(13,15),(14,18),(16,20),(18,19)]; let x : List Nat := [0,2,2,0,2,1,1,0,2,1,0,2,0,1,2,2,0,0,1,0,1]; let verts := List.range 21; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 1 0 18; let middle := swap x 1 0 first; let second := reach edges x 1 0 10; let oldOther := swap x 1 0 second; let aug := (18,10) :: edges; let both := reach aug x 1 0 18; let other := reach aug x 1 0 10; let post := swap x 1 0 both; proper edges x = true ∧ first = [0,9,17,18,19] ∧ second = [3,5,6,7,10,12,13,16,20] ∧ middle ≠ oldOther ∧ proper edges middle = true ∧ proper edges oldOther = true ∧ proper aug x = true ∧ proper aug middle = false ∧ proper aug oldOther = false ∧ both = [0,3,5,6,7,9,10,12,13,16,17,18,19,20] ∧ other = both ∧ post = [1,2,2,1,2,0,0,1,2,0,1,2,1,0,2,2,1,1,0,1,0] ∧ proper aug post = true) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
