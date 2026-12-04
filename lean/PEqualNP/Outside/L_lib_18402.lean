import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_18402 : (let edges : List (Nat × Nat) := [(0,5),(0,6),(0,9),(0,10),(0,12),(0,13),(0,14),(0,15),(1,2),(1,5),(1,7),(1,12),(1,14),(1,15),(2,6),(2,12),(2,14),(3,7),(3,9),(3,11),(3,13),(4,5),(4,14),(4,15),(5,7),(5,10),(6,7),(6,9),(6,11),(7,14),(7,15),(8,9),(8,11),(8,12),(8,13),(9,12),(9,14),(9,15),(10,13),(10,15),(11,12),(11,13),(11,14),(11,15)]; let x : List Nat := [2,2,1,2,2,0,0,1,2,1,1,1,0,0,0,0]; let verts := List.range 16; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 1 2 7; let middle := swap x 1 2 first; let second := reach edges x 1 2 4; let oldOther := swap x 1 2 second; let aug := (7,4) :: edges; let both := reach aug x 1 2 7; let other := reach aug x 1 2 4; let post := swap x 1 2 both; proper edges x = true ∧ first = [0,1,2,3,7,8,9,10,11] ∧ second = [4] ∧ middle ≠ oldOther ∧ proper edges middle = true ∧ proper edges oldOther = true ∧ proper aug x = true ∧ proper aug middle = false ∧ proper aug oldOther = false ∧ both = [0,1,2,3,4,7,8,9,10,11] ∧ other = both ∧ post = [1,1,2,1,1,0,0,2,1,2,2,2,0,0,0,0] ∧ proper aug post = true) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
