import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8884 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(1,2),(2,4),(2,5),(3,4)]; let x : List Int := [0,3,0,2,-3,0]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (-12 : Int) ∧ d - a = (47 : Int) ∧ (3 : Int) * q + d - 2 * a = (125 : Int) := by
  decide +kernel
