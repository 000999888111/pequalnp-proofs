import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8873 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,6),(1,4),(1,5),(2,4),(2,6),(3,5),(3,6),(3,7),(4,6),(4,7),(5,7)]; let x : List Int := [2,2,0,0,-2,-3,-2,-3]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (18 : Int) ∧ d - a = (92 : Int) ∧ (8 : Int) * q + d - 3 * a = (328 : Int) := by
  decide +kernel
