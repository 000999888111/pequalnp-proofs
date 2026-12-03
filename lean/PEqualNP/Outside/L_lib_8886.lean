import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8886 :
    let edges : List (Nat × Nat) := [(0,3),(0,4),(1,5),(2,3),(2,4),(3,5),(4,5)]; let x : List Int := [1,1,-1,0,3,-2]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (-16 : Int) ∧ d - a = (60 : Int) ∧ (15 : Int) * q + d - 4 * a = (348 : Int) := by
  decide +kernel
