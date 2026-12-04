import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_12631 :
  let edges : List (Nat × Nat) := [(0,4),(0,6),(0,10),(1,2),(1,4),(2,7),(3,11),(4,7),(4,9),(4,10),(4,11),(5,7),(6,7),(6,8),(6,9),(6,10),(7,10),(9,10)]; let x : List Nat := [1,2,0,2,0,0,0,1,2,1,2,1]; let verts := List.range 12; let proper := fun (es : List (Nat × Nat)) (y : List Nat) => es.all (fun e => y.getD e.1 3 != y.getD e.2 3); let reach := fun (es : List (Nat × Nat)) (y : List Nat) (a b root : Nat) => let eligible := fun (v : Nat) => y.getD v 3 == a || y.getD v 3 == b; let usable := es.filter (fun e => eligible e.1 && eligible e.2); let step := fun (s : Nat) => usable.foldl (fun (t : Nat) e => if t.testBit e.1 || t.testBit e.2 then t ||| (1 <<< e.1) ||| (1 <<< e.2) else t) s; let state := verts.foldl (fun (p : Nat × Bool) _ => if p.2 then p else let t := step p.1; (t,t == p.1)) ((1 <<< root : Nat),false); verts.filter (fun v => state.1.testBit v); let swap := fun (y : List Nat) (a b : Nat) (s : List Nat) => verts.map (fun v => let k := y.getD v 3; if s.contains v then (if k == a then b else a) else k); let first := reach edges x 1 2 11; let middle := swap x 1 2 first; proper edges x = true ∧ first = [3,11] ∧ middle = [1,2,0,1,0,0,0,1,2,1,2,2] ∧ proper edges middle = true := by
  decide +kernel
