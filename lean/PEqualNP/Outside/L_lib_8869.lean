import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8869 :
    let edges : List (Nat × Nat) := [(0,3),(0,4),(1,3),(1,4),(1,5),(1,7),(2,5),(2,6),(2,7),(4,5),(4,6),(4,7)]; let x : List Int := [1,-2,-3,-1,-2,-3,3,3]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (-24 : Int) ∧ d - a = (163 : Int) ∧ (3 : Int) * q + d - 2 * a = (325 : Int) := by
  decide +kernel
