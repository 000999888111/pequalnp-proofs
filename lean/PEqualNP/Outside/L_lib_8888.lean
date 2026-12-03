import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8888 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,5),(0,6),(1,2),(1,6),(2,4),(2,5),(3,6),(4,5),(4,6),(5,6)]; let x : List Int := [3,-1,2,1,1,1,0]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (24 : Int) ∧ d - a = (49 : Int) ∧ (15 : Int) * q + d - 4 * a = (232 : Int) := by
  decide +kernel
