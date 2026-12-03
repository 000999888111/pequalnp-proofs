import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_8949 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,7),(2,3),(2,4),(2,6),(2,7),(4,7)]; let x : List Int := [4,-4,4,4,-4,-4,4,-4]; let y : List Int := [-4,4,4,4,-4,4,-4,-4]; let q := fun (z : List Int) => edges.foldl (fun (s : Int) e => s + (z.getD e.1 0 - z.getD e.2 0) ^ 2) 0; let norm := fun (z : List Int) => z.foldl (fun (s : Int) v => s + v ^ 2) 0; x.sum = 0 ∧ y.sum = 0 ∧ 0 < norm x ∧ 0 < norm y ∧ 2 * q x = 7 * norm x ∧ 1 * q y = 4 * norm y ∧ (7 : Nat) * 1 < 4 * 2 := by
  decide +kernel
