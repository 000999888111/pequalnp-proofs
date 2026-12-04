import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17669

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_lib_17669

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_17669 :
  (let edges : List (Nat × Nat) := [(0,1),(0,4),(0,5),(0,11),(0,12),(1,2),(1,6),(1,10),(1,12),(2,8),(3,5),(3,10),(3,12),(4,5),(4,13),(5,8),(5,9),(5,13),(6,9),(7,8),(7,13),(8,9),(8,12),(8,13),(9,12),(11,12),(12,13)]; let x : List Int := [-1,2,1,-2,0,-1,2,3,3,-3,1,-3,3,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [2,3,4,6,8,9,12]; let right : List Nat := [0,1,5,7,8,10,11]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (910 : Int) ∧ bh 4 = (1407 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 15 ∧ boundary right = 16 ∧ boundary left < boundary right) := by
  decide +kernel
