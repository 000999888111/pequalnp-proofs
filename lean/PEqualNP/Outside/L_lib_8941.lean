import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8941 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(2,5),(2,6),(3,5),(3,6),(5,6)]; let x : List Int := [4,-3,4,4,-3,-3,-3]; let y : List Int := [4,4,4,-3,-3,-3,-3]; let q := fun (z : List Int) => edges.foldl (fun (s : Int) e => s + (z.getD e.1 0 - z.getD e.2 0) ^ 2) 0; let norm := fun (z : List Int) => z.foldl (fun (s : Int) v => s + v ^ 2) 0; x.sum = 0 ∧ y.sum = 0 ∧ 0 < norm x ∧ 0 < norm y ∧ 12 * q x = 49 * norm x ∧ 3 * q y = 14 * norm y ∧ (49 : Nat) * 3 < 14 * 12 := by
  decide +kernel
