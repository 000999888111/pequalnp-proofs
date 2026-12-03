import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8887 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,6),(1,6),(2,3),(2,4),(3,5)]; let x : List Int := [0,-1,1,3,2,1,0]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (16 : Int) ∧ d - a = (20 : Int) ∧ (15 : Int) * q + d - 4 * a = (212 : Int) := by
  decide +kernel
