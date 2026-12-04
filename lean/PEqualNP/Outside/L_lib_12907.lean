import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12907 : (let edges : List (Nat × Nat) := [(0,1),(0,2),(0,6),(0,8),(1,3),(1,4),(1,6),(1,7),(1,9),(2,3),(2,4),(2,5),(2,7),(2,8),(3,6),(3,7),(4,6),(4,7),(4,8),(4,9),(5,6),(5,7),(5,9),(6,8),(6,9),(7,8),(7,9),(8,9)]; let x : List Int := [1,3,1,2,3,3,-2,0,3,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (84 : Int) ∧ d - a = (222 : Int) ∧ bh 3 = (494 : Int)) := by
  decide +kernel
