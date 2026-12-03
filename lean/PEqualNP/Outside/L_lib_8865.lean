import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8865 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,5),(0,7),(1,2),(1,3),(1,5),(1,7),(2,6),(2,7),(3,4),(3,7),(4,5),(4,6),(4,7),(6,7)]; let x : List Int := [-3,-1,3,0,1,-1,-3,-2]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (-30 : Int) ∧ d - a = (175 : Int) ∧ (3 : Int) * q + d - 2 * a = (307 : Int) := by
  decide +kernel
