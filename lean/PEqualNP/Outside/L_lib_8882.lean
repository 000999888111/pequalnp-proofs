import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8882 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,4),(2,5),(3,4),(3,5),(4,6),(5,6)]; let x : List Int := [-1,-2,-1,0,2,0,-3]; let atV := fun (v : Nat) => x.getD v 0; let a := edges.foldl (fun (s : Int) e => s + 2 * atV e.1 * atV e.2) 0; let d := edges.foldl (fun (s : Int) e => s + atV e.1 ^ 2 + atV e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) v => s + v ^ 2) 0; a = (-14 : Int) ∧ d - a = (57 : Int) ∧ (3 : Int) * q + d - 2 * a = (128 : Int) := by
  decide +kernel
