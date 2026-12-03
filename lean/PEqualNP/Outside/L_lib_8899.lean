import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8899 :
    let edges : List (Nat × Nat) := [(0,1),(0,5),(0,7),(1,2),(1,3),(1,4),(1,6),(2,4),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7)]; let x : List Int := [-1,-1,-3,-2,3,-3,0,-3]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (-36 : Int) ∧ d - a = (186 : Int) ∧ (8 : Int) * q + d - 3 * a = (594 : Int) := by
  decide +kernel
