import Mathlib

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_10510 :
    let edges : List (Nat × Nat × Nat) := [(0,6,3),(0,7,3),(1,7,3),(2,5,3),(2,6,3),(2,7,3),(3,5,3),(3,6,3),(3,7,2),(4,6,2),(5,6,1),(5,7,1)]; let delta := fun (c : Nat → Nat) (a b : Nat) => (c b + 3 - c a) % 3; let valid := fun (c : Nat → Nat) => edges.all (fun e => let d := delta c e.1 e.2.1; d != 0 && (e.2.2 == 3 || e.2.2 == d)); let col := fun (k j : Nat) => if j == 0 then 0 else k / 3 ^ (j-1) % 3; let solutions := (List.range 2187).filter (fun k => valid (col k)); (List.range 3).map (fun b => (solutions.filter (fun k => col k 1 == b)).length) = [2,1,1] ∧ ([1,2] : List Nat).map (fun b => (solutions.filter (fun k => delta (col k) 2 7 == b)).length) = [0,4] := by
  exact ⟨rfl, rfl⟩
