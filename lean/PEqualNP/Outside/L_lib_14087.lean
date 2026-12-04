import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14087 : (let edges : List (Nat × Nat) := [(0,2),(0,8),(0,9),(1,2),(1,3),(1,5),(1,6),(1,7),(1,8),(2,3),(2,4),(2,5),(2,8),(2,9),(3,5),(3,6),(3,8),(4,5),(4,7),(4,9),(5,6),(5,8),(5,9),(6,9),(7,8),(7,9)]; let x : List Int := [-1,-3,0,-3,-2,2,1,2,0,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-38 : Int) ∧ d - a = (210 : Int) ∧ bh 2 = (347 : Int)) := by
  decide +kernel
