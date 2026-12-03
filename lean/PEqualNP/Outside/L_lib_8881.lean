import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8881 :
    let edges : List (Nat × Nat) := [(0,3),(0,5),(1,6),(2,4),(2,5),(3,4),(3,7),(4,5),(5,6),(6,7)]; let x : List Int := [1,0,1,-3,3,2,2,0]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (10 : Int) ∧ d - a = (76 : Int) ∧ (15 : Int) * q + d - 4 * a = (466 : Int) := by
  decide +kernel
