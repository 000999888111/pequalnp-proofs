import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_9919_aux

set_option maxRecDepth 100000 in
theorem main :
    let edges : List (Nat × Nat × Nat) := [(0,1,1),(0,4,3),(0,5,3),(0,6,2),(1,2,2),(1,5,3),(1,6,1),(2,3,3),(2,5,2),(2,6,3),(2,7,3),(4,5,1),(5,7,2),(6,7,2)]; let delta := fun (c : Nat → Nat) (a b : Nat) => (c b + 3 - c a) % 3; let valid := fun (c : Nat → Nat) => edges.all (fun e => let d := delta c e.1 e.2.1; d != 0 && (e.2.2 == 3 || e.2.2 == d)); let col := fun (k j : Nat) => if j == 0 then 0 else k / 3 ^ (j-1) % 3; let solutions := (List.range 2187).filter (fun k => valid (col k)); (List.range 3).map (fun b => (solutions.filter (fun k => col k 1 == b)).length) = [0,2,0] ∧ ([1,2] : List Nat).map (fun b => (solutions.filter (fun k => delta (col k) 0 4 == b)).length) = [2,0] := by
  first
    | decide +kernel
    | decide
    | rfl

end PEqualNP.Outside.L_lib_9919_aux

theorem PEqualNP.Outside.L_lib_9919 :
    let edges : List (Nat × Nat × Nat) := [(0,1,1),(0,4,3),(0,5,3),(0,6,2),(1,2,2),(1,5,3),(1,6,1),(2,3,3),(2,5,2),(2,6,3),(2,7,3),(4,5,1),(5,7,2),(6,7,2)]; let delta := fun (c : Nat → Nat) (a b : Nat) => (c b + 3 - c a) % 3; let valid := fun (c : Nat → Nat) => edges.all (fun e => let d := delta c e.1 e.2.1; d != 0 && (e.2.2 == 3 || e.2.2 == d)); let col := fun (k j : Nat) => if j == 0 then 0 else k / 3 ^ (j-1) % 3; let solutions := (List.range 2187).filter (fun k => valid (col k)); (List.range 3).map (fun b => (solutions.filter (fun k => col k 1 == b)).length) = [0,2,0] ∧ ([1,2] : List Nat).map (fun b => (solutions.filter (fun k => delta (col k) 0 4 == b)).length) = [2,0] :=
  PEqualNP.Outside.L_lib_9919_aux.main
