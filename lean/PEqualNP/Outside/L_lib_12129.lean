import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12129 : (let edges : List (Nat × Nat) := [(0,2),(0,4),(0,5),(0,6),(0,8),(0,9),(1,4),(1,7),(1,8),(1,9),(2,4),(2,5),(2,7),(2,9),(3,4),(3,8),(4,7),(4,8),(4,9),(5,7),(5,8),(6,7),(7,8),(8,9)]; let x : List Int := [-2,-3,-3,0,1,3,1,3,2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-46 : Int) ∧ d - a = (283 : Int) ∧ bh 4 = (1126 : Int)) := by
  decide
