import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17737_aux

set_option maxRecDepth 100000 in
theorem main :
    let edges : List (Nat × Nat) := [(0,4),(0,5),(1,6),(1,9),(2,5),(2,6),(2,8),(3,6),(3,10),(4,7),(5,9),(6,7)]; let x : List Int := [-3,-2,0,-2,-3,-1,0,1,-2,3,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [1,3,6,7,10]; let right : List Nat := [0,1,2,4,6]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (428 : Int) ∧ bh 4 = (726 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 3 ∧ boundary right = 7 ∧ boundary left < boundary right := by
  first
    | decide +kernel
    | decide
    | rfl

end PEqualNP.Outside.L_lib_17737_aux

theorem PEqualNP.Outside.L_lib_17737 :
    let edges : List (Nat × Nat) := [(0,4),(0,5),(1,6),(1,9),(2,5),(2,6),(2,8),(3,6),(3,10),(4,7),(5,9),(6,7)]; let x : List Int := [-3,-2,0,-2,-3,-1,0,1,-2,3,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [1,3,6,7,10]; let right : List Nat := [0,1,2,4,6]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (428 : Int) ∧ bh 4 = (726 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 3 ∧ boundary right = 7 ∧ boundary left < boundary right :=
  PEqualNP.Outside.L_lib_17737_aux.main
