import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_16308 : (let edges : List (Nat × Nat) := [(0,1),(0,3),(0,5),(0,6),(0,7),(0,9),(1,2),(1,3),(1,4),(1,7),(1,8),(1,9),(2,4),(2,5),(2,8),(3,4),(3,5),(3,10),(4,6),(4,8),(4,9),(5,7),(5,8),(6,8),(6,10),(7,8),(7,10),(8,9),(8,10),(9,10)]; let x : List Int := [-2,2,-1,2,0,3,2,1,-1,0,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,3,4,6]; let right : List Nat := [0,4,5,6,7]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (302 : Int) ∧ bh 3 = (480 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 14 ∧ boundary right = 16 ∧ boundary left < boundary right) := by
  decide +kernel
