import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8860 :
    let edges : List (Nat × Nat) := [(0,2),(0,5),(1,4),(2,4),(2,5),(3,5),(4,5)]; let x : List Int := [3,0,-1,-1,1,-3]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (-20 : Int) ∧ d - a = (81 : Int) ∧ (8 : Int) * q + d - 3 * a = (289 : Int) := by
  decide +kernel
