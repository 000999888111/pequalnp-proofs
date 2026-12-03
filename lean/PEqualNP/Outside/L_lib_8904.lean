import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8904 :
    let edges : List (Nat × Nat) := [(0,4),(0,6),(1,2),(1,4),(1,6),(2,5),(3,4),(3,5),(4,5),(5,6),(5,7),(6,7)]; let x : List Int := [3,-1,1,-1,1,-2,0,-3]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (8 : Int) ∧ d - a = (59 : Int) ∧ (8 : Int) * q + d - 3 * a = (251 : Int) := by
  decide +kernel
