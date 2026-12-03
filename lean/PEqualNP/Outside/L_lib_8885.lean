import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8885 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,5),(1,4),(1,6),(2,3),(2,6),(3,4),(3,5),(5,6)]; let x : List Int := [-1,0,2,-2,1,-2,3]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (-2 : Int) ∧ d - a = (76 : Int) ∧ (15 : Int) * q + d - 4 * a = (427 : Int) := by
  decide +kernel
