import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_14348 : (let edges : List (Nat × Nat) := [(0,1),(0,3),(0,6),(0,9),(0,10),(0,14),(1,2),(1,4),(1,6),(1,11),(1,12),(2,5),(2,7),(2,9),(2,10),(3,4),(3,6),(3,13),(4,6),(4,7),(5,6),(5,10),(5,11),(6,7),(6,12),(7,8),(7,10),(7,12),(9,10),(9,11),(9,12),(9,13),(9,14),(12,14)]; let x : List Nat := [2,0,2,0,2,0,1,0,2,0,1,1,2,1,1]; let verts := List.range 15; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 1 2 11; let middle := swap x 1 2 first; let second := reach edges x 1 2 12; let oldOther := swap x 1 2 second; let aug := (11,12) :: edges; let both := reach aug x 1 2 11; let other := reach aug x 1 2 12; let post := swap x 1 2 both; proper edges x = true ∧ first = [11] ∧ second = [0,2,4,6,10,12,14] ∧ middle ≠ oldOther ∧ proper edges middle = true ∧ proper edges oldOther = true ∧ proper aug x = true ∧ proper aug middle = false ∧ proper aug oldOther = false ∧ both = [0,2,4,6,10,11,12,14] ∧ other = both ∧ post = [1,0,1,0,1,0,2,0,2,0,2,2,1,1,2] ∧ proper aug post = true) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
