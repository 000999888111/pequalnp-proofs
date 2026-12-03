import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8892 :
    let edges : List (Nat × Nat) := [(0,3),(0,5),(1,2),(1,6),(2,3),(2,5),(4,5)]; let x : List Int := [2,2,-1,2,1,3,0]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (12 : Int) ∧ d - a = (43 : Int) ∧ (15 : Int) * q + d - 4 * a = (352 : Int) := by
  decide +kernel
