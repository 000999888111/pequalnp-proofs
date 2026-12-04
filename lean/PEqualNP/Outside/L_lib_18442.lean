import PEqualNP.Defs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_18442 :
    let edges : List (Nat × Nat) :=
      [(0,3),(0,4),(0,6),(0,10),(0,11),(0,12),(1,3),(1,4),(1,5),(1,7),(1,10),(1,11),(2,3),(2,8),(2,11),(2,12),(2,14),
       (3,7),(3,8),(3,13),(4,6),(4,8),(4,13),(5,6),(5,9),(5,10),(5,12),(5,14),
       (6,9),(6,10),(6,11),(7,10),(7,11),(8,10),(8,11),(9,12),(9,13),(11,12)];
    let x : List Nat := [2,1,2,0,0,2,1,2,1,0,0,0,1,2,1];
    let verts := List.range 15;
    let proper := fun (es : List (Nat × Nat)) (y : List Nat) =>
      es.all (fun e => y.getD e.1 3 != y.getD e.2 3);
    let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) =>
      let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b;
      let usable := es.filter (fun e => eligible e.1 && eligible e.2);
      let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s;
      let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false);
      verts.filter (fun v => state.1.testBit v);
    let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) =>
      verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k);
    let first := reach edges x 2 1 13;
    let middle := swap x 2 1 first;
    let second := reach edges x 2 1 1;
    let oldOther := swap x 2 1 second;
    let aug := (13,1) :: edges;
    let both := reach aug x 2 1 13;
    let other := reach aug x 2 1 1;
    let post := swap x 2 1 both;
    proper edges x = true ∧
      first = [13] ∧
      second = [0,1,2,5,6,7,8,12,14] ∧
      middle ≠ oldOther ∧
      proper edges middle = true ∧
      proper edges oldOther = true ∧
      proper aug x = true ∧
      proper aug middle = false ∧
      proper aug oldOther = false ∧
      both = [0,1,2,5,6,7,8,12,13,14] ∧
      other = both ∧
      post = [1,2,1,0,0,1,2,1,2,0,0,0,2,1,2] ∧
      proper aug post = true := by
  decide +kernel
