import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_8955 :
  let edges : List (Nat × Nat) := [(0,2),(0,6),(1,2),(1,3),(1,4),(1,6),(2,4),(2,5),(2,6)]; let x : List Int := [4,-3,-3,-3,-3,4,4]; let y : List Int := [-3,-3,-3,4,-3,4,4]; let q := fun (z : List Int) => edges.foldl (fun (s : Int) e => s + (z.getD e.1 0 - z.getD e.2 0) ^ 2) 0; let norm := fun (z : List Int) => z.foldl (fun (s : Int) v => s + v ^ 2) 0; x.sum = 0 ∧ y.sum = 0 ∧ 0 < norm x ∧ 0 < norm y ∧ 3 * q x = 7 * norm x ∧ 12 * q y = 35 * norm y ∧ (7 : Nat) * 12 < 35 * 3 := by
  decide +kernel
