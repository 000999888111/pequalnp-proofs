import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12248 : (let edges : List (Nat × Nat) := [(0,7),(0,8),(1,5),(1,6),(1,7),(1,8),(2,4),(3,6),(3,7),(4,8),(5,6),(6,7),(6,8),(7,8)]; let x : List Int := [0,-3,0,-3,1,-1,-1,1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-6 : Int) ∧ d - a = (119 : Int) ∧ bh 3 = (379 : Int)) := by
  decide +kernel
