import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17476 : (let edges : List (Nat × Nat) := [(0,2),(0,3),(0,5),(0,6),(0,8),(0,9),(1,2),(1,5),(1,7),(1,9),(2,4),(2,5),(2,6),(2,9),(3,5),(3,8),(4,6),(4,7),(5,6),(5,8),(6,7),(6,9),(7,8),(7,9)]; let x : List Int := [0,-1,0,2,0,-1,-1,2,-1,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-14 : Int) ∧ d - a = (86 : Int) ∧ bh 3 = (242 : Int)) := by
  decide
