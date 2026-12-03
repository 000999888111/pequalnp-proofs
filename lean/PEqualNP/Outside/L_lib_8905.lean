import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8905 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,5),(0,7),(1,2),(1,3),(1,6),(1,7),(2,3),(3,4),(3,5),(3,6),(5,7)]; let x : List Int := [-2,-3,2,-2,1,0,-2,0]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (24 : Int) ∧ d - a = (83 : Int) ∧ (8 : Int) * q + d - 3 * a = (243 : Int) := by
  decide +kernel
