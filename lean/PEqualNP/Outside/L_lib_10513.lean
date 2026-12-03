import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_10513 : (let edges : List (Nat × Nat × Nat) := [(0,1,3),(0,2,3),(0,4,1),(0,5,1),(0,7,2),(1,4,3),(1,5,3),(2,4,3),(2,5,3),(3,4,3),(3,7,2),(4,6,3),(4,7,3),(5,7,3)]; let delta := fun (c : Nat → Nat) (a b : Nat) => (c b + 3 - c a) % 3; let valid := fun (c : Nat → Nat) => edges.all (fun e => let d := delta c e.1 e.2.1; d != 0 && (e.2.2 == 3 || e.2.2 == d)); let col := fun (k j : Nat) => if j == 0 then 0 else k / 3 ^ (j-1) % 3; let solutions := (List.range 2187).filter (fun k => valid (col k)); (List.range 3).map (fun b => (solutions.filter (fun k => col k 1 == b)).length) = [0,0,2] ∧ ([1,2] : List Nat).map (fun b => (solutions.filter (fun k => delta (col k) 5 7 == b)).length) = [2,0]) := by
  decide +kernel
