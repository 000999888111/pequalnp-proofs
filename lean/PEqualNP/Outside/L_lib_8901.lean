import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8901 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,6),(1,4),(2,3),(2,4),(2,5)]; let x : List Int := [-1,1,2,-3,3,1,3]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (8 : Int) ∧ d - a = (55 : Int) ∧ (15 : Int) * q + d - 4 * a = (541 : Int) := by
  decide +kernel
