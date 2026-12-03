import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8902 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(2,5),(2,6),(3,4),(3,6),(4,5),(5,6)]; let x : List Int := [-2,1,0,-3,-3,-1,2]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (18 : Int) ∧ d - a = (104 : Int) ∧ (8 : Int) * q + d - 3 * a = (292 : Int) := by
  decide +kernel
