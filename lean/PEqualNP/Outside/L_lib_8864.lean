import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8864 :
    let edges : List (Nat × Nat) := [(0,4),(0,6),(1,6),(2,3),(2,5),(3,4),(3,5),(3,6),(5,6)]; let x : List Int := [3,-1,1,0,3,2,-2]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (6 : Int) ∧ d - a = (61 : Int) ∧ (3 : Int) * q + d - 2 * a = (139 : Int) := by
  decide +kernel
