import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8870 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,4),(3,4),(3,5)]; let x : List Int := [-3,1,-1,2,1,0]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (-6 : Int) ∧ d - a = (69 : Int) ∧ (8 : Int) * q + d - 3 * a = (209 : Int) := by
  decide +kernel
