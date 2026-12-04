import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_14805 : (let edges : List (Nat × Nat) := [(0,2),(0,6),(0,7),(0,8),(0,9),(0,10),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,3),(2,4),(2,6),(2,11),(2,12),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,11),(4,5),(4,7),(4,11),(4,12),(5,6),(5,9),(5,11),(6,9),(6,10),(6,11),(6,12),(7,10),(7,12),(8,9),(8,10),(9,10),(9,11),(9,12),(10,12),(11,12)]; let x : List Int := [2,1,0,-2,-2,-2,-2,-3,0,1,-3,0,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,2,3,5,7,8]; let right : List Nat := [1,2,5,6,9,10]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (333 : Int) ∧ bh 3 = (503 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 23 ∧ boundary right = 24 ∧ boundary left < boundary right) := by
  decide +kernel
