import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_18395 : (let edges : List (Nat × Nat) := [(0,2),(0,5),(0,8),(0,9),(0,13),(1,2),(1,7),(1,9),(1,10),(1,13),(2,4),(2,5),(3,8),(3,9),(3,10),(3,11),(3,13),(4,6),(4,13),(6,7),(6,11),(7,9),(7,10),(7,12),(8,11),(8,12),(11,12)]; let x : List Nat := [2,1,0,1,2,1,1,2,0,0,0,2,1,0]; let verts := List.range 14; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 0 1 10; let middle := swap x 0 1 first; let second := reach edges x 0 1 6; let oldOther := swap x 0 1 second; let aug := (10,6) :: edges; let both := reach aug x 0 1 10; let other := reach aug x 0 1 6; let post := swap x 0 1 both; proper edges x = true ∧ first = [1,2,3,5,8,9,10,12,13] ∧ second = [6] ∧ middle ≠ oldOther ∧ proper edges middle = true ∧ proper edges oldOther = true ∧ proper aug x = true ∧ proper aug middle = false ∧ proper aug oldOther = false ∧ both = [1,2,3,5,6,8,9,10,12,13] ∧ other = both ∧ post = [2,0,1,0,2,0,0,2,1,1,1,2,0,1] ∧ proper aug post = true) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
