import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_17375 : (let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,7),(0,8),(1,2),(1,6),(2,5),(2,6),(2,9),(3,4),(4,5),(4,7),(4,9),(5,6),(6,9),(7,8),(8,9)]; let x : List Int := [2,0,1,-2,3,-1,2,-3,0,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-58 : Int) ∧ d - a = (185 : Int) ∧ bh 3 = (565 : Int)) := by
  decide +kernel
