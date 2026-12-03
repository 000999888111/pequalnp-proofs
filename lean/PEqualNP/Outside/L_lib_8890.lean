import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8890 : (let edges : List (Nat × Nat) := [(0,1),(0,5),(1,2),(1,4),(2,4),(2,6),(2,7),(3,4),(3,5),(4,5),(5,6),(5,7),(6,7)]; let x : List Int := [-1,-2,1,-3,-1,-1,0,3]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (18 : Int) ∧ d - a = (54 : Int) ∧ (15 : Int) * q + d - 4 * a = (390 : Int)) := by
  decide
