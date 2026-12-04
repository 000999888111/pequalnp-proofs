import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17471 : (let edges : List (Nat × Nat) := [(0,1),(0,2),(0,5),(2,3),(3,4),(3,7),(6,8),(7,8)]; let x : List Int := [3,-2,2,3,-1,-2,0,-1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-18 : Int) ∧ d - a = (109 : Int) ∧ bh 4 = (778 : Int)) := by
  decide
