import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14265 : (let edges : List (Nat × Nat) := [(0,1),(0,4),(0,5),(0,7),(0,9),(1,3),(1,4),(1,7),(1,9),(2,3),(2,4),(2,7),(3,6),(3,8),(3,9),(4,6),(4,7),(4,8),(4,9),(5,6),(5,9),(6,7),(6,9),(8,9)]; let x : List Int := [0,-2,-2,-2,2,3,0,1,-2,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (0 : Int) ∧ d - a = (152 : Int) ∧ bh 4 = (662 : Int)) := by
  decide
