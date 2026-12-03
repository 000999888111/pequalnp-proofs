import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_8674 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(1,2),(2,3),(2,4),(3,4)]; let dom : List (List Nat) := [[0,1,2],[0,1,2],[0,1,2],[0,1,2],[0,1,2]]; let ok := fun (k z : Nat) => let c := fun (i : Nat) => if i == 0 then 0 else if i == 1 then k / 3 else if i == 2 then k % 3 else z / 3^(i-3) % 3; (List.range 5).all (fun i => (dom.getD i []).contains (c i)) && edges.all (fun e => c e.1 != c e.2); (List.range 9).filter (fun k => (List.range 9).any (ok k)) = [5,7] := by
  decide +kernel
