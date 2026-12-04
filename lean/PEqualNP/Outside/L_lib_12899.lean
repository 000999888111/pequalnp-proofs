import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12899 : (let edges : List (Nat × Nat) := [(0,4),(0,5),(1,2),(1,3),(1,5),(1,6),(1,7),(2,3),(2,6),(2,7),(3,4),(3,6),(3,7),(4,5),(4,7),(6,7)]; let x : List Int := [-2,3,3,-3,-1,-2,-3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-26 : Int) ∧ d - a = (212 : Int) ∧ bh 4 = (965 : Int)) := by
  decide +kernel
