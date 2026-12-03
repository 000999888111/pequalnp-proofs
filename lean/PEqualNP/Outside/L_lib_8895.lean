import Mathlib

theorem PEqualNP.Outside.L_lib_8895 :
  let edges : List (Nat × Nat) := [(0,2),(0,6),(1,4),(1,5),(2,3),(3,5),(4,5),(5,6)]; let x : List Int := [-2,2,-1,-2,0,-3,-3]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (38 : Int) ∧ d - a = (42 : Int) ∧ (3 : Int) * q + d - 2 * a = (97 : Int) := by
  decide
