import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13722 : (let edges : List (Nat × Nat) := [(0,1),(1,2),(1,3),(1,4),(1,5),(1,8),(2,5),(2,6),(2,7),(3,6),(3,8),(4,5),(4,6),(4,8),(5,6),(6,7),(6,8),(7,8)]; let x : List Int := [-1,3,0,2,3,1,1,-2,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (30 : Int) ∧ d - a = (100 : Int) ∧ bh 2 = (160 : Int)) := by
  decide
