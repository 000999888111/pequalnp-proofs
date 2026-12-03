import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8876 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,5),(1,3),(1,7),(2,3),(2,5),(2,7),(3,6),(4,7),(5,6)]; let x : List Int := [2,-1,0,2,2,3,0,-3]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (6 : Int) ∧ d - a = (87 : Int) ∧ (8 : Int) * q + d - 3 * a = (323 : Int) := by
  decide +kernel
