import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_17745 : (let edges : List (Nat × Nat) := [(0,2),(0,4),(1,7),(1,10),(2,4),(2,7),(3,5),(3,7),(4,6),(4,8),(4,9),(4,10),(5,8),(6,7),(6,9),(6,10),(7,8),(7,9),(8,9),(8,10)]; let x : List Int := [3,0,-2,3,2,0,2,0,3,-3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,2,4,5,7]; let right : List Nat := [2,5,7,9,10]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (373 : Int) ∧ bh 3 = (643 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 11 ∧ boundary right = 15 ∧ boundary left < boundary right) := by
  decide +kernel
