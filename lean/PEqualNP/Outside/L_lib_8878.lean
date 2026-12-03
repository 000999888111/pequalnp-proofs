import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8878 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,5),(0,6),(1,5),(1,6),(2,4),(3,5),(4,6)]; let x : List Int := [-3,-1,-1,-2,-2,3,-2]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (10 : Int) ∧ d - a = (85 : Int) ∧ (8 : Int) * q + d - 3 * a = (321 : Int) := by
  decide +kernel
