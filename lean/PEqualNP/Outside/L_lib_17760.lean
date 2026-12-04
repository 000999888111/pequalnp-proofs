import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_17760 : (let edges : List (Nat × Nat) := [(0,8),(0,9),(1,2),(1,4),(1,6),(1,8),(2,4),(2,5),(2,7),(2,9),(2,10),(3,5),(3,8),(5,7),(7,8),(8,9)]; let x : List Int := [3,1,1,3,-1,-3,1,-1,-1,-2,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [1,2,4,6,7]; let right : List Nat := [0,4,5,6,9]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (524 : Int) ∧ bh 4 = (827 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 6 ∧ boundary right = 9 ∧ boundary left < boundary right) := by
  decide +kernel
