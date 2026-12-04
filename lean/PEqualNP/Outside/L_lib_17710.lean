import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17710_aux

set_option maxRecDepth 100000 in
theorem main :
    let edges : List (Nat × Nat) := [(0,1),(0,8),(0,10),(1,3),(1,5),(1,13),(2,4),(2,7),(2,8),(2,13),(3,11),(4,6),(4,7),(4,11),(4,13),(5,9),(5,12),(6,13),(7,10),(7,11),(7,13),(8,10),(8,12),(10,13),(11,13)]; let x : List Int := [-3,1,0,3,1,3,0,1,-2,1,2,1,1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,2,4,6,7,8,10]; let right : List Nat := [1,3,4,5,7,8,13]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (222 : Int) ∧ bh 4 = (706 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 9 ∧ boundary right = 18 ∧ boundary left < boundary right := by
  first
    | decide +kernel
    | decide
    | rfl

end PEqualNP.Outside.L_lib_17710_aux

theorem PEqualNP.Outside.L_lib_17710 :
    let edges : List (Nat × Nat) := [(0,1),(0,8),(0,10),(1,3),(1,5),(1,13),(2,4),(2,7),(2,8),(2,13),(3,11),(4,6),(4,7),(4,11),(4,13),(5,9),(5,12),(6,13),(7,10),(7,11),(7,13),(8,10),(8,12),(10,13),(11,13)]; let x : List Int := [-3,1,0,3,1,3,0,1,-2,1,2,1,1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,2,4,6,7,8,10]; let right : List Nat := [1,3,4,5,7,8,13]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (222 : Int) ∧ bh 4 = (706 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 9 ∧ boundary right = 18 ∧ boundary left < boundary right :=
  PEqualNP.Outside.L_lib_17710_aux.main
