import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8861 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,3),(1,4),(1,6),(2,3),(2,6),(2,7),(3,5),(3,6),(4,7),(5,6),(6,7)]; let x : List Int := [0,0,3,2,-1,1,0,-3]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (4 : Int) ∧ d - a = (94 : Int) ∧ (3 : Int) * q + d - 2 * a = (162 : Int) := by
  decide +kernel
