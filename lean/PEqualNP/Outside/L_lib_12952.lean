import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12952 : (let edges : List (Nat × Nat) := [(0,5),(0,6),(0,8),(0,9),(1,3),(1,6),(1,7),(1,8),(2,3),(2,4),(2,6),(2,8),(3,4),(3,6),(3,9),(5,7),(5,8),(7,9),(8,9)]; let x : List Int := [1,1,2,2,-2,2,-2,-3,2,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-26 : Int) ∧ d - a = (169 : Int) ∧ bh 4 = (832 : Int)) := by
  decide +kernel
