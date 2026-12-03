import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8897 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,5),(1,2),(1,4),(2,3),(2,4),(4,5)]; let x : List Int := [-1,2,2,1,1,-1]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (14 : Int) ∧ d - a = (20 : Int) ∧ (8 : Int) * q + d - 3 * a = (88 : Int) := by
  decide +kernel
