import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_16307 : (let edges : List (Nat × Nat) := [(0,1),(0,5),(0,9),(0,10),(0,11),(1,2),(1,4),(1,5),(1,7),(1,8),(1,9),(1,11),(2,3),(2,4),(2,5),(2,6),(2,9),(2,10),(3,4),(3,5),(3,7),(3,8),(3,9),(3,11),(4,5),(4,6),(4,7),(4,9),(4,10),(4,11),(5,6),(5,8),(5,10),(5,11),(6,7),(6,9),(6,10),(6,11),(7,8),(7,10),(8,9),(8,10),(9,11),(10,11)]; let x : List Int := [3,-1,3,1,1,1,2,-1,-2,2,3,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [1,2,3,4,9,10]; let right : List Nat := [0,1,3,5,9,10]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (482 : Int) ∧ bh 3 = (721 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 25 ∧ boundary right = 27 ∧ boundary left < boundary right) := by
  decide +kernel
