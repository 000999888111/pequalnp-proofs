import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_17378 : (let edges : List (Nat × Nat) := [(0,3),(0,4),(0,6),(0,9),(1,7),(1,8),(2,3),(2,4),(2,6),(3,4),(3,9),(4,8),(5,6),(5,7),(6,7),(8,9)]; let x : List Int := [1,-3,0,3,-3,-1,-2,2,-3,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-4 : Int) ∧ d - a = (158 : Int) ∧ bh 2 = (303 : Int)) := by
  decide +kernel
