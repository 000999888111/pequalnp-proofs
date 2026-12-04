import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16019_aux

set_option maxRecDepth 100000 in
theorem main :
    let edges : List (Nat × Nat) := [(0,1),(0,4),(0,7),(0,10),(0,12),(1,2),(1,3),(1,7),(1,8),(1,10),(1,11),(1,12),(1,13),(2,5),(2,7),(2,9),(3,4),(3,5),(3,6),(3,10),(3,12),(3,13),(4,5),(4,6),(4,7),(5,7),(5,8),(6,8),(6,12),(7,9),(8,10),(8,12),(11,12),(11,13),(12,13)]; let x : List Int := [1,0,0,3,-3,1,3,1,0,1,-1,-1,3,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,3,4,6,10,12,13]; let right : List Nat := [2,6,7,8,10,11,13]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (337 : Int) ∧ bh 4 = (825 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 14 ∧ boundary right = 22 ∧ boundary left < boundary right := by
  first
    | decide +kernel
    | decide
    | rfl

end PEqualNP.Outside.L_lib_16019_aux

theorem PEqualNP.Outside.L_lib_16019 :
    let edges : List (Nat × Nat) := [(0,1),(0,4),(0,7),(0,10),(0,12),(1,2),(1,3),(1,7),(1,8),(1,10),(1,11),(1,12),(1,13),(2,5),(2,7),(2,9),(3,4),(3,5),(3,6),(3,10),(3,12),(3,13),(4,5),(4,6),(4,7),(5,7),(5,8),(6,8),(6,12),(7,9),(8,10),(8,12),(11,12),(11,13),(12,13)]; let x : List Int := [1,0,0,3,-3,1,3,1,0,1,-1,-1,3,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,3,4,6,10,12,13]; let right : List Nat := [2,6,7,8,10,11,13]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (337 : Int) ∧ bh 4 = (825 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 14 ∧ boundary right = 22 ∧ boundary left < boundary right :=
  PEqualNP.Outside.L_lib_16019_aux.main
