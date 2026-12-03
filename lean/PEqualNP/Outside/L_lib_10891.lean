import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_10891_aux

set_option maxRecDepth 100000 in
theorem main :
    let edges : List (Nat × Nat × Nat) := [(0,1,3),(0,3,3),(0,5,3),(0,6,2),(1,2,1),(1,4,2),(1,5,2),(1,7,3),(2,3,3),(2,5,3)]; let delta := fun (c : Nat → Nat) (a b : Nat) => (c b + 3 - c a) % 3; let valid := fun (c : Nat → Nat) => edges.all (fun e => let d := delta c e.1 e.2.1; d != 0 && (e.2.2 == 3 || e.2.2 == d)); let col := fun (k j : Nat) => if j == 0 then 0 else k / 3 ^ (j-1) % 3; let solutions := (List.range 2187).filter (fun k => valid (col k)); (List.range 3).map (fun b => (solutions.filter (fun k => col k 1 == b)).length) = [0,0,4] ∧ ([1,2] : List Nat).map (fun b => (solutions.filter (fun k => delta (col k) 2 5 == b)).length) = [4,0] := by
  first
    | decide +kernel
    | decide
    | rfl

end PEqualNP.Outside.L_lib_10891_aux

theorem PEqualNP.Outside.L_lib_10891 :
    let edges : List (Nat × Nat × Nat) := [(0,1,3),(0,3,3),(0,5,3),(0,6,2),(1,2,1),(1,4,2),(1,5,2),(1,7,3),(2,3,3),(2,5,3)]; let delta := fun (c : Nat → Nat) (a b : Nat) => (c b + 3 - c a) % 3; let valid := fun (c : Nat → Nat) => edges.all (fun e => let d := delta c e.1 e.2.1; d != 0 && (e.2.2 == 3 || e.2.2 == d)); let col := fun (k j : Nat) => if j == 0 then 0 else k / 3 ^ (j-1) % 3; let solutions := (List.range 2187).filter (fun k => valid (col k)); (List.range 3).map (fun b => (solutions.filter (fun k => col k 1 == b)).length) = [0,0,4] ∧ ([1,2] : List Nat).map (fun b => (solutions.filter (fun k => delta (col k) 2 5 == b)).length) = [4,0] :=
  PEqualNP.Outside.L_lib_10891_aux.main
