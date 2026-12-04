import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_16317 : (let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,6),(0,8),(0,9),(0,10),(1,2),(1,4),(1,6),(1,8),(1,9),(2,3),(2,4),(2,5),(2,6),(2,8),(2,9),(3,6),(3,7),(3,9),(3,10),(4,5),(4,9),(5,8),(5,10),(6,8),(6,9),(6,10),(8,9),(8,10)]; let x : List Int := [-3,0,0,-2,-2,0,0,-1,0,0,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,3,6,7,10]; let right : List Nat := [1,4,6,7,10]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (192 : Int) ∧ bh 4 = (310 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 12 ∧ boundary right = 17 ∧ boundary left < boundary right) := by
  decide +kernel
