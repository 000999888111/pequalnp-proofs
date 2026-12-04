import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12151 : (let edges : List (Nat × Nat) := [(0,2),(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(1,2),(1,5),(1,7),(2,4),(2,5),(2,6),(3,4),(3,7),(3,8),(3,9),(4,8),(4,9),(5,7),(6,9),(7,8)]; let x : List Int := [-1,3,-3,0,-1,3,2,-1,3,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-56 : Int) ∧ d - a = (232 : Int) ∧ bh 2 = (420 : Int)) := by
  decide
