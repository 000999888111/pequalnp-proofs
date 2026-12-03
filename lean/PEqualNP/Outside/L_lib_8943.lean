import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8943 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,5),(0,6),(1,2),(1,3),(1,6),(2,3),(2,6),(3,5)]; let x : List Int := [-3,-3,4,4,4,-3,-3]; let y : List Int := [4,4,4,-3,-3,-3,-3]; let q := fun (z : List Int) => edges.foldl (fun (s : Int) e => s + (z.getD e.1 0 - z.getD e.2 0) ^ 2) 0; let norm := fun (z : List Int) => z.foldl (fun (s : Int) v => s + v ^ 2) 0; x.sum = 0 ∧ y.sum = 0 ∧ 0 < norm x ∧ 0 < norm y ∧ 2 * q x = 7 * norm x ∧ 12 * q y = 49 * norm y ∧ (7 : Nat) * 12 < 49 * 2 := by
  decide +kernel
