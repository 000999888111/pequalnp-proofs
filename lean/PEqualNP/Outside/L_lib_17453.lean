import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17453 : (let edges : List (Nat × Nat) := [(0,2),(0,4),(0,8),(1,2),(1,3),(1,4),(1,6),(2,3),(2,6),(2,8),(2,9),(3,6),(3,8),(4,7),(4,8),(5,6),(5,7),(5,8),(5,9),(6,8),(6,9),(7,9)]; let x : List Int := [2,-1,3,0,0,-1,1,1,-3,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-32 : Int) ∧ d - a = (173 : Int) ∧ bh 2 = (286 : Int)) := by
  decide
