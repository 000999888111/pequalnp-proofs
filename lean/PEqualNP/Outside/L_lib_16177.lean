import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16177_aux

set_option maxRecDepth 100000 in
theorem main :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,5),(0,7),(0,8),(0,10),(0,12),(1,2),(1,5),(1,11),(1,12),(2,3),(2,5),(2,7),(2,8),(3,5),(3,7),(3,8),(3,9),(3,11),(3,12),(4,5),(4,8),(4,12),(5,8),(5,9),(5,10),(5,11),(5,12),(6,10),(6,12),(7,8),(7,9),(7,11),(7,12),(8,11),(9,11),(9,12)]; let x : List Int := [2,-3,1,2,-1,-2,2,2,0,-3,2,2,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [2,3,4,5,6,12]; let right : List Nat := [0,2,3,6,8,12]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (720 : Int) ∧ bh 4 = (1079 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 21 ∧ boundary right = 22 ∧ boundary left < boundary right := by
  first
    | decide +kernel
    | decide
    | rfl

end PEqualNP.Outside.L_lib_16177_aux

theorem PEqualNP.Outside.L_lib_16177 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,5),(0,7),(0,8),(0,10),(0,12),(1,2),(1,5),(1,11),(1,12),(2,3),(2,5),(2,7),(2,8),(3,5),(3,7),(3,8),(3,9),(3,11),(3,12),(4,5),(4,8),(4,12),(5,8),(5,9),(5,10),(5,11),(5,12),(6,10),(6,12),(7,8),(7,9),(7,11),(7,12),(8,11),(9,11),(9,12)]; let x : List Int := [2,-3,1,2,-1,-2,2,2,0,-3,2,2,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [2,3,4,5,6,12]; let right : List Nat := [0,2,3,6,8,12]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (720 : Int) ∧ bh 4 = (1079 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 21 ∧ boundary right = 22 ∧ boundary left < boundary right :=
  PEqualNP.Outside.L_lib_16177_aux.main
