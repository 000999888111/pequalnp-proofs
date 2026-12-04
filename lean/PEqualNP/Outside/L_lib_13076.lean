import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13076 : (let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,5),(0,6),(0,7),(0,9),(1,2),(1,5),(1,6),(1,9),(2,5),(2,6),(2,7),(2,8),(3,6),(3,7),(3,8),(3,9),(4,6),(4,9),(5,7),(6,7)]; let x : List Int := [-1,1,0,1,0,1,3,1,-1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (10 : Int) ∧ d - a = (76 : Int) ∧ bh 2 = (114 : Int)) := by
  decide
