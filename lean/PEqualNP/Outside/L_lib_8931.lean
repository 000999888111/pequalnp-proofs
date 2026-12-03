import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8931 :
    let edges : List (Nat × Nat) := [(0,1),(0,4),(0,5),(1,3),(2,3),(3,4)]; let x : List Int := [3,-3,-3,-3,3,3]; let y : List Int := [3,-3,3,3,-3,-3]; let q := fun (z : List Int) => edges.foldl (fun (s : Int) e => s + (z.getD e.1 0 - z.getD e.2 0) ^ 2) 0; let norm := fun (z : List Int) => z.foldl (fun (s : Int) v => s + v ^ 2) 0; x.sum = 0 ∧ y.sum = 0 ∧ 0 < norm x ∧ 0 < norm y ∧ 3 * q x = 4 * norm x ∧ 3 * q y = 10 * norm y ∧ (4 : Nat) * 3 < 10 * 3 := by
  decide +kernel
