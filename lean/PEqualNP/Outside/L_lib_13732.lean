import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13732 : (let edges : List (Nat × Nat) := [(0,2),(0,3),(0,9),(1,2),(1,3),(1,9),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(3,4),(3,6),(3,8),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(6,7),(6,8),(6,9),(7,8),(8,9)]; let x : List Int := [0,-1,0,-1,-3,-1,-3,-3,3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (26 : Int) ∧ d - a = (202 : Int) ∧ bh 4 = (709 : Int)) := by
  decide +kernel
