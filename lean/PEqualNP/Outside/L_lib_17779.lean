import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_17779 : (let edges : List (Nat × Nat) := [(0,3),(0,4),(0,8),(0,11),(0,13),(1,2),(1,4),(1,6),(1,7),(1,8),(1,9),(1,10),(2,11),(3,4),(3,5),(3,7),(3,8),(3,9),(3,11),(4,5),(4,8),(4,10),(4,13),(5,6),(5,9),(5,12),(6,7),(6,11),(7,8),(7,10),(7,13),(9,13),(11,12)]; let x : List Int := [-3,-1,-1,2,1,1,3,-3,2,2,-2,3,-1,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,3,6,7,10,11,13]; let right : List Nat := [3,4,5,7,9,11,13]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (562 : Int) ∧ bh 3 = (909 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 16 ∧ boundary right = 18 ∧ boundary left < boundary right) := by
  decide +kernel
