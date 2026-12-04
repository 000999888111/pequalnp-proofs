import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_14752 : (let edges : List (Nat × Nat) := [(0,1),(0,2),(0,8),(0,10),(0,11),(0,12),(1,3),(1,5),(1,11),(2,5),(2,6),(2,11),(2,12),(3,6),(3,7),(3,8),(4,5),(4,6),(5,9),(5,10),(6,7),(6,10),(6,11),(6,12),(7,11),(7,13),(8,9),(8,12),(9,11),(10,12),(12,13)]; let x : List Int := [-1,2,3,2,2,0,-1,0,3,2,3,-1,0,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,3,7,8,10,13]; let right : List Nat := [1,2,6,7,8,10,13]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (366 : Int) ∧ bh 3 = (616 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 14 ∧ boundary right = 22 ∧ boundary left < boundary right) := by
  decide +kernel
