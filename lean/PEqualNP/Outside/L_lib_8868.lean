import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8868 : (let edges : List (Nat × Nat) := [(0,1),(0,2),(1,5),(2,3),(2,5),(2,6),(3,6),(4,6),(5,6)]; let x : List Int := [2,-1,-2,-1,-2,-3,-1]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (26 : Int) ∧ d - a = (37 : Int) ∧ (3 : Int) * q + d - 2 * a = (83 : Int)) := by
  decide
