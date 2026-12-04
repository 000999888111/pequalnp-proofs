import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_14344 : (let edges : List (Nat × Nat) := [(0,2),(0,4),(0,6),(0,10),(0,14),(1,4),(2,3),(2,8),(2,11),(2,14),(3,13),(3,15),(4,13),(5,7),(5,10),(5,15),(6,7),(6,12),(6,13),(7,8),(7,9),(7,10),(8,11),(8,15),(9,12),(10,11),(11,12),(11,14),(13,14)]; let x : List Nat := [2,2,0,1,0,1,0,2,1,0,0,2,1,2,1,0]; let verts := List.range 16; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 2 0 7; let middle := swap x 2 0 first; let second := reach edges x 2 0 15; let oldOther := swap x 2 0 second; let aug := (7,15) :: edges; let both := reach aug x 2 0 7; let other := reach aug x 2 0 15; let post := swap x 2 0 both; proper edges x = true ∧ first = [0,1,2,4,6,7,9,10,11,13] ∧ second = [15] ∧ middle ≠ oldOther ∧ proper edges middle = true ∧ proper edges oldOther = true ∧ proper aug x = true ∧ proper aug middle = false ∧ proper aug oldOther = false ∧ both = [0,1,2,4,6,7,9,10,11,13,15] ∧ other = both ∧ post = [0,0,2,1,2,1,2,0,1,2,2,0,1,0,1,2] ∧ proper aug post = true) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
