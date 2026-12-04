import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17709_aux

set_option maxRecDepth 100000 in
theorem main :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,8),(0,12),(1,2),(1,5),(1,7),(1,8),(1,9),(1,13),(2,4),(2,6),(2,7),(2,11),(2,13),(3,9),(4,5),(4,6),(4,7),(4,8),(4,11),(4,12),(5,7),(6,7),(6,8),(6,13),(7,11),(8,10),(8,11),(10,12),(10,13),(11,12)]; let x : List Int := [1,-2,1,-2,3,1,-2,-2,-1,-1,3,3,-1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,3,6,7,9,12]; let right : List Nat := [1,2,3,6,7,10,11]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (436 : Int) ∧ bh 3 = (706 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 18 ∧ boundary right = 19 ∧ boundary left < boundary right := by
  first
    | decide +kernel
    | decide
    | rfl

end PEqualNP.Outside.L_lib_17709_aux

theorem PEqualNP.Outside.L_lib_17709 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,8),(0,12),(1,2),(1,5),(1,7),(1,8),(1,9),(1,13),(2,4),(2,6),(2,7),(2,11),(2,13),(3,9),(4,5),(4,6),(4,7),(4,8),(4,11),(4,12),(5,7),(6,7),(6,8),(6,13),(7,11),(8,10),(8,11),(10,12),(10,13),(11,12)]; let x : List Int := [1,-2,1,-2,3,1,-2,-2,-1,-1,3,3,-1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,3,6,7,9,12]; let right : List Nat := [1,2,3,6,7,10,11]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (436 : Int) ∧ bh 3 = (706 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 18 ∧ boundary right = 19 ∧ boundary left < boundary right :=
  PEqualNP.Outside.L_lib_17709_aux.main
