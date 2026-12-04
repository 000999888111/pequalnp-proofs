import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17360 : (let edges : List (Nat × Nat) := [(0,2),(0,4),(0,5),(0,6),(1,3),(2,3),(3,5),(3,6),(3,8),(4,5),(4,7),(4,8),(5,8),(6,8),(7,8)]; let x : List Int := [-2,0,-3,-3,1,-1,3,0,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (4 : Int) ∧ d - a = (115 : Int) ∧ bh 4 = (613 : Int)) := by
  decide
