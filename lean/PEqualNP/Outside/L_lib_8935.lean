import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8935 :
    let edges : List (Nat × Nat) := [(0,4),(1,2),(1,3),(2,3),(2,5),(2,6),(3,5),(3,7),(4,6),(5,7)]; let x : List Int := [-4,4,4,4,-4,-4,4,-4]; let y : List Int := [-4,-4,4,4,-4,-4,4,4]; let q := fun (z : List Int) => edges.foldl (fun (s : Int) e => s + (z.getD e.1 0 - z.getD e.2 0) ^ 2) 0; let norm := fun (z : List Int) => z.foldl (fun (s : Int) v => s + v ^ 2) 0; x.sum = 0 ∧ y.sum = 0 ∧ 0 < norm x ∧ 0 < norm y ∧ 1 * q x = 2 * norm x ∧ 1 * q y = 3 * norm y ∧ (2 : Nat) * 1 < 3 * 1 := by
  decide +kernel
