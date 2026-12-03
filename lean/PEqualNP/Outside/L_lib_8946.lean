import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8946 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,5),(2,3),(2,4),(2,5),(3,5),(4,5)]; let x : List Int := [3,3,3,-3,-3,-3]; let y : List Int := [3,-3,3,-3,3,-3]; let q := fun (z : List Int) => edges.foldl (fun (s : Int) e => s + (z.getD e.1 0 - z.getD e.2 0) ^ 2) 0; let norm := fun (z : List Int) => z.foldl (fun (s : Int) v => s + v ^ 2) 0; x.sum = 0 ∧ y.sum = 0 ∧ 0 < norm x ∧ 0 < norm y ∧ 3 * q x = 10 * norm x ∧ 1 * q y = 4 * norm y ∧ (10 : Nat) * 1 < 4 * 3 := by
  decide +kernel
