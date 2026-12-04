import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_15015_aux

set_option maxRecDepth 100000 in
theorem main :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,5),(0,9),(0,10),(1,3),(1,4),(1,6),(1,9),(1,10),(1,11),(2,5),(2,7),(2,9),(2,10),(3,6),(3,7),(3,8),(3,9),(4,5),(4,6),(4,7),(4,11),(5,6),(5,7),(5,8),(5,9),(5,10),(6,8),(6,9),(7,8),(7,9),(7,11),(8,9),(8,11),(9,10),(10,11)]; let x : List Int := [-2,-2,1,1,-3,3,3,3,3,-1,-2,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [3,4,5,6,8,10]; let right : List Nat := [0,5,6,7,10,11]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (778 : Int) ∧ bh 4 = (1180 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 21 ∧ boundary right = 23 ∧ boundary left < boundary right := by
  first
    | decide +kernel
    | decide
    | rfl

end PEqualNP.Outside.L_lib_15015_aux

theorem PEqualNP.Outside.L_lib_15015 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,5),(0,9),(0,10),(1,3),(1,4),(1,6),(1,9),(1,10),(1,11),(2,5),(2,7),(2,9),(2,10),(3,6),(3,7),(3,8),(3,9),(4,5),(4,6),(4,7),(4,11),(5,6),(5,7),(5,8),(5,9),(5,10),(6,8),(6,9),(7,8),(7,9),(7,11),(8,9),(8,11),(9,10),(10,11)]; let x : List Int := [-2,-2,1,1,-3,3,3,3,3,-1,-2,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [3,4,5,6,8,10]; let right : List Nat := [0,5,6,7,10,11]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (778 : Int) ∧ bh 4 = (1180 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 21 ∧ boundary right = 23 ∧ boundary left < boundary right :=
  PEqualNP.Outside.L_lib_15015_aux.main
