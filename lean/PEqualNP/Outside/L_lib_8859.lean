import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8859 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,6),(1,2),(1,5),(2,3),(2,5),(2,6),(3,4),(4,5),(5,6)]; let x : List Int := [2,-3,-1,2,1,-3,-3]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (36 : Int) ∧ d - a = (73 : Int) ∧ (8 : Int) * q + d - 3 * a = (297 : Int) := by
  decide +kernel
