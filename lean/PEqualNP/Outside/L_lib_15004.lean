import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_15004 : (let edges : List (Nat × Nat) := [(0,1),(0,6),(0,7),(0,8),(0,9),(1,3),(1,4),(2,4),(2,6),(3,4),(3,7),(3,9),(4,5),(4,6),(4,7),(5,7),(6,7),(6,8),(7,8),(7,10)]; let x : List Int := [2,-2,3,1,1,0,1,-3,3,-1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [2,4,6,8,10]; let right : List Nat := [0,2,5,8,9]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (592 : Int) ∧ bh 4 = (910 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 9 ∧ boundary right = 10 ∧ boundary left < boundary right) := by
  decide +kernel
