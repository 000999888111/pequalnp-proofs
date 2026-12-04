import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17465 : (let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,7),(0,8),(1,4),(1,6),(2,5),(2,8),(3,4),(3,5),(3,6),(4,5),(4,7),(4,8),(5,9),(7,9)]; let x : List Int := [3,2,-1,-2,2,-1,-1,2,2,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (52 : Int) ∧ d - a = (82 : Int) ∧ bh 3 = (266 : Int)) := by
  decide +kernel
