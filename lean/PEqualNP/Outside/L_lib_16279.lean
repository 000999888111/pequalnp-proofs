import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_16279 : (let edges : List (Nat × Nat) := [(0,1),(0,6),(0,10),(1,2),(1,3),(1,8),(1,9),(1,11),(2,3),(2,4),(2,7),(2,8),(2,10),(2,11),(3,4),(3,5),(3,6),(3,8),(3,9),(3,11),(4,6),(4,7),(4,8),(4,9),(4,11),(5,6),(5,7),(5,8),(5,9),(5,10),(5,11),(6,8),(6,10),(6,11),(7,10),(8,9),(8,10),(9,11)]; let x : List Int := [-2,0,-2,1,3,3,0,1,-2,2,0,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,2,7,10,11]; let right : List Nat := [3,4,6,8,9,10]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (318 : Int) ∧ bh 3 = (486 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 17 ∧ boundary right = 20 ∧ boundary left < boundary right) := by
  decide +kernel
