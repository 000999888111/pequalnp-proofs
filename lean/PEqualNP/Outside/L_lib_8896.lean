import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8896 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,5),(1,2),(1,5),(2,3),(3,4)]; let x : List Int := [-2,3,1,0,-3,1]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (4 : Int) ∧ d - a = (62 : Int) ∧ (15 : Int) * q + d - 4 * a = (410 : Int) := by
  decide +kernel
