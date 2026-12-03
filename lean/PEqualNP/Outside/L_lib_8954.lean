import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8954 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,7),(1,4),(1,6),(2,3),(2,5),(2,7),(3,6),(4,5),(5,7)]; let x : List Int := [-4,4,-4,4,4,-4,4,-4]; let y : List Int := [-4,-4,-4,4,4,4,-4,4]; let q := fun (z : List Int) => edges.foldl (fun (s : Int) e => s + (z.getD e.1 0 - z.getD e.2 0) ^ 2) 0; let norm := fun (z : List Int) => z.foldl (fun (s : Int) v => s + v ^ 2) 0; x.sum = 0 ∧ y.sum = 0 ∧ 0 < norm x ∧ 0 < norm y ∧ 1 * q x = 2 * norm x ∧ 2 * q y = 7 * norm y ∧ (2 : Nat) * 2 < 7 * 1 := by
  decide +kernel
