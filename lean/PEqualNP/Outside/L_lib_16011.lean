import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16011_aux

set_option maxRecDepth 100000 in
theorem main :
    let edges : List (Nat × Nat) := [(0,1),(0,5),(0,6),(0,7),(0,10),(0,12),(1,2),(1,3),(1,4),(1,5),(1,6),(1,8),(1,12),(1,13),(2,3),(2,5),(2,6),(2,8),(2,9),(2,10),(2,12),(2,13),(3,5),(3,6),(3,8),(3,9),(3,10),(3,11),(3,12),(4,6),(4,8),(4,9),(4,11),(4,12),(5,8),(5,9),(5,10),(5,11),(5,12),(5,13),(6,8),(6,10),(6,11),(6,12),(7,8),(8,9),(8,12),(8,13),(9,11),(9,13),(10,11),(10,13),(11,12),(12,13)]; let x : List Int := [-2,0,0,-3,-1,2,-1,-1,-2,-2,-3,-2,0,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [1,3,5,8,10,12,13]; let right : List Nat := [1,3,5,8,9,10,11]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (397 : Int) ∧ bh 4 = (600 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 28 ∧ boundary right = 29 ∧ boundary left < boundary right := by
  first
    | decide +kernel
    | decide
    | rfl

end PEqualNP.Outside.L_lib_16011_aux

theorem PEqualNP.Outside.L_lib_16011 :
    let edges : List (Nat × Nat) := [(0,1),(0,5),(0,6),(0,7),(0,10),(0,12),(1,2),(1,3),(1,4),(1,5),(1,6),(1,8),(1,12),(1,13),(2,3),(2,5),(2,6),(2,8),(2,9),(2,10),(2,12),(2,13),(3,5),(3,6),(3,8),(3,9),(3,10),(3,11),(3,12),(4,6),(4,8),(4,9),(4,11),(4,12),(5,8),(5,9),(5,10),(5,11),(5,12),(5,13),(6,8),(6,10),(6,11),(6,12),(7,8),(8,9),(8,12),(8,13),(9,11),(9,13),(10,11),(10,13),(11,12),(12,13)]; let x : List Int := [-2,0,0,-3,-1,2,-1,-1,-2,-2,-3,-2,0,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [1,3,5,8,10,12,13]; let right : List Nat := [1,3,5,8,9,10,11]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (397 : Int) ∧ bh 4 = (600 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 28 ∧ boundary right = 29 ∧ boundary left < boundary right :=
  PEqualNP.Outside.L_lib_16011_aux.main
