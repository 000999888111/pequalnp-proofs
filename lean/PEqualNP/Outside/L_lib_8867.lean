import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8867 :
    let edges : List (Nat × Nat) := [(0,5),(0,6),(1,6),(1,7),(2,4),(2,5),(2,7),(3,6),(4,7)]; let x : List Int := [1,-2,-3,2,3,-1,-1,1]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (-20 : Int) ∧ d - a = (87 : Int) ∧ (15 : Int) * q + d - 4 * a = (597 : Int) := by
  decide +kernel
