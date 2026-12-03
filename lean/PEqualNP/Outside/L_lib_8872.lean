import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8872 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,6),(1,7),(2,4),(2,6),(2,7),(3,5),(3,6),(4,7),(6,7)]; let x : List Int := [-2,1,-1,3,1,-2,0,-1]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (-16 : Int) ∧ d - a = (92 : Int) ∧ (3 : Int) * q + d - 2 * a = (171 : Int) := by
  decide +kernel
