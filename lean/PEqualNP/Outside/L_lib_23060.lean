import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_lib_23060 : (let edges : List (Nat × Nat) := [(0,6),(0,7),(0,8),(0,11),(0,12),(1,3),(1,15),(1,19),(2,12),(2,14),(2,17),(2,20),(3,7),(3,9),(3,12),(3,20),(4,13),(4,17),(4,18),(4,20),(5,11),(5,14),(5,17),(6,7),(6,9),(6,10),(6,11),(6,13),(6,14),(6,16),(7,20),(8,10),(8,12),(8,14),(8,15),(8,16),(10,16),(13,16),(14,17),(14,19),(14,20),(15,17),(15,18),(16,18),(18,20),(19,20)]; let x : List Nat := [2,0,2,2,2,2,0,1,0,1,1,1,1,1,1,2,2,0,1,2,0]; let verts := List.range 21; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 1 2 11; let middle := swap x 1 2 first; let second := reach edges x 1 2 16; let oldOther := swap x 1 2 second; let aug := (11,16) :: edges; let both := reach aug x 1 2 11; let other := reach aug x 1 2 16; let post := swap x 1 2 both; proper edges x = true ∧ first = [0,2,3,5,7,9,11,12,14,19] ∧ second = [4,10,13,15,16,18] ∧ middle ≠ oldOther ∧ proper edges middle = true ∧ proper edges oldOther = true ∧ proper aug x = true ∧ proper aug middle = false ∧ proper aug oldOther = false ∧ both = [0,2,3,4,5,7,9,10,11,12,13,14,15,16,18,19] ∧ other = both ∧ post = [1,0,1,1,1,1,0,2,0,2,2,2,2,2,2,1,1,0,2,1,0] ∧ proper aug post = true) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
