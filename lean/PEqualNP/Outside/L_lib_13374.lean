import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13374 : (let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,8),(0,9),(1,2),(1,3),(1,4),(1,5),(1,9),(2,3),(2,4),(2,5),(2,6),(2,9),(3,4),(3,5),(3,8),(3,9),(4,5),(4,6),(4,7),(4,8),(5,7),(5,8),(5,9),(6,7),(6,9),(7,9)]; let x : List Int := [2,-1,0,0,-1,-1,0,-2,0,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (14 : Int) ∧ d - a = (71 : Int) ∧ bh 3 = (163 : Int)) := by
  decide
