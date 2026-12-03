import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_8710 :
  let holds := fun (m x : Nat) (r : List Nat) => ((List.range m).foldl (fun a i => a + (r.getD i 0) * (x / 3^i % 3)) 0) % 3 == r.getD m 0; let orig : List (List Nat) := [[2,2,0,2,0],[1,0,1,2,0],[0,2,2,1,2]]; let reduced : List (List Nat) := [[2,1,1,0],[2,1,2,2]]; let xs := List.range 27; xs.all (fun x => ((List.range 3).filter (fun y => orig.all (holds 4 (x+27*y)))).length == (if reduced.all (holds 3 x) then 1 else 0)) = true ∧ xs.filter (fun x => reduced.all (holds 3 x)) = [20,21,25] := by
  decide +kernel
