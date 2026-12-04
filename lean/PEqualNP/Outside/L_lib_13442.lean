import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13442 : (let edges : List (Nat × Nat) := [(0,2),(0,6),(1,9),(2,5),(2,7),(2,8),(3,5),(3,9),(4,6),(4,7),(5,8)]; let x : List Int := [3,0,0,-3,-3,0,0,3,-2,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-12 : Int) ∧ d - a = (94 : Int) ∧ bh 2 = (229 : Int)) := by
  decide +kernel
