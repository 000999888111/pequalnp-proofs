import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8891 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,5),(1,4),(2,5),(3,4)]; let x : List Int := [1,3,3,3,1,-2]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (14 : Int) ∧ d - a = (54 : Int) ∧ (8 : Int) * q + d - 3 * a = (290 : Int) := by
  decide +kernel
