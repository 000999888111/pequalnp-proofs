import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_10858_aux

set_option maxRecDepth 100000 in
theorem main :
    let edges : List (Nat × Nat × Nat) := [(0,1,3),(0,3,3),(0,4,3),(0,7,2),(1,2,3),(1,5,1),(2,3,1),(2,6,3),(2,7,3),(3,5,3),(4,6,3)]; let delta := fun (c : Nat → Nat) (a b : Nat) => (c b + 3 - c a) % 3; let valid := fun (c : Nat → Nat) => edges.all (fun e => let d := delta c e.1 e.2.1; d != 0 && (e.2.2 == 3 || e.2.2 == d)); let cs := List.range 3; let col := fun (k a b j : Nat) => if j == 0 then 0 else if j == 6 then a else if j == 7 then b else k / 3 ^ (j-1) % 3; let views := (List.range 243).map (fun k => let sizes := cs.map (fun a => (cs.filter (fun b => valid (col k a b))).length); (sizes.sum,(sizes.filter (fun s => s != 0)).length)); (List.range 10).map (fun s => (views.filter (fun w => w.1 == s)).length) = [237,5,1,0,0,0,0,0,0,0] ∧ (List.range 4).map (fun s => (views.filter (fun w => w.2 == s)).length) = [237,5,1,0] := by
  first
    | decide +kernel
    | decide
    | rfl

end PEqualNP.Outside.L_lib_10858_aux

theorem PEqualNP.Outside.L_lib_10858 :
    let edges : List (Nat × Nat × Nat) := [(0,1,3),(0,3,3),(0,4,3),(0,7,2),(1,2,3),(1,5,1),(2,3,1),(2,6,3),(2,7,3),(3,5,3),(4,6,3)]; let delta := fun (c : Nat → Nat) (a b : Nat) => (c b + 3 - c a) % 3; let valid := fun (c : Nat → Nat) => edges.all (fun e => let d := delta c e.1 e.2.1; d != 0 && (e.2.2 == 3 || e.2.2 == d)); let cs := List.range 3; let col := fun (k a b j : Nat) => if j == 0 then 0 else if j == 6 then a else if j == 7 then b else k / 3 ^ (j-1) % 3; let views := (List.range 243).map (fun k => let sizes := cs.map (fun a => (cs.filter (fun b => valid (col k a b))).length); (sizes.sum,(sizes.filter (fun s => s != 0)).length)); (List.range 10).map (fun s => (views.filter (fun w => w.1 == s)).length) = [237,5,1,0,0,0,0,0,0,0] ∧ (List.range 4).map (fun s => (views.filter (fun w => w.2 == s)).length) = [237,5,1,0] :=
  PEqualNP.Outside.L_lib_10858_aux.main
