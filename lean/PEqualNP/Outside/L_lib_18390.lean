import PEqualNP.Defs

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_18390 :
  let edges : List (Nat × Nat) := [(0,3),(0,4),(0,5),(0,8),(0,9),(0,10),(0,12),(0,14),(1,2),(1,5),(1,7),(1,8),(2,4),(2,6),(2,10),(2,12),(2,14),(3,4),(3,11),(3,12),(4,6),(4,7),(4,9),(4,13),(5,7),(6,14),(7,9),(7,10),(8,11),(8,12),(8,14),(9,12),(9,13),(9,14),(10,11),(10,13),(11,12),(12,13),(13,14)];
  let x : List Nat := [2,1,0,0,1,0,2,2,0,0,1,2,1,2,1];
  let verts := List.range 15;
  let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3);
  let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b;
  let usable := es.filter (fun e => eligible e.1 && eligible e.2);
  let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s;
  let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v);
  let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k);
  let first := reach edges x 0 2 3;
  let middle := swap x 0 2 first;
  let second := reach edges x 0 2 6;
  let oldOther := swap x 0 2 second;
  let aug := (3,6) :: edges;
  let both := reach aug x 0 2 3;
  let other := reach aug x 0 2 6;
  let post := swap x 0 2 both; proper edges x = true ∧ first = [0,3,5,7,8,9,11,13] ∧ second = [2,6] ∧ middle ≠ oldOther ∧ proper edges middle = true ∧ proper edges oldOther = true ∧ proper aug x = true ∧ proper aug middle = false ∧ proper aug oldOther = false ∧ both = [0,2,3,5,6,7,8,9,11,13] ∧ other = both ∧ post = [0,1,2,2,1,2,0,0,2,2,1,0,1,0,1] ∧ proper aug post = true := by
  decide +kernel
