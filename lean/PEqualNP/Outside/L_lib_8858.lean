import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8858 :
    let edges : List (Nat × Nat) := [(0,3),(0,5),(1,2),(1,5),(2,5),(2,6),(3,4),(4,5),(4,7),(5,6),(6,7)]; let x : List Int := [1,0,1,-2,3,-1,0,3]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (-8 : Int) ∧ d - a = (71 : Int) ∧ (15 : Int) * q + d - 4 * a = (470 : Int) := by
  decide +kernel
