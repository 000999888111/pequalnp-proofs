import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8903 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,5),(0,6),(1,2),(1,3),(1,4),(1,6),(2,5),(3,4),(4,5),(4,6),(5,6)]; let x : List Int := [0,1,2,1,3,-3,0]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (-12 : Int) ∧ d - a = (103 : Int) ∧ (15 : Int) * q + d - 4 * a = (499 : Int) := by
  decide +kernel
