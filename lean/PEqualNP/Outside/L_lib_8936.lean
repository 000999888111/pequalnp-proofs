import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_8936_aux

set_option maxRecDepth 100000 in
theorem main :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(1,4),(2,4),(3,4),(4,5)]; let x : List Int := [-3,3,-3,3,3,-3]; let y : List Int := [3,3,-3,3,-3,-3]; let q := fun (z : List Int) => edges.foldl (fun (s : Int) e => s + (z.getD e.1 0 - z.getD e.2 0) ^ 2) 0; let norm := fun (z : List Int) => z.foldl (fun (s : Int) v => s + v ^ 2) 0; x.sum = 0 ∧ y.sum = 0 ∧ 0 < norm x ∧ 0 < norm y ∧ 1 * q x = 2 * norm x ∧ 3 * q y = 8 * norm y ∧ (2 : Nat) * 3 < 8 * 1 := by
  first
    | decide +kernel
    | decide
    | rfl

end PEqualNP.Outside.L_lib_8936_aux

theorem PEqualNP.Outside.L_lib_8936 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(1,4),(2,4),(3,4),(4,5)]; let x : List Int := [-3,3,-3,3,3,-3]; let y : List Int := [3,3,-3,3,-3,-3]; let q := fun (z : List Int) => edges.foldl (fun (s : Int) e => s + (z.getD e.1 0 - z.getD e.2 0) ^ 2) 0; let norm := fun (z : List Int) => z.foldl (fun (s : Int) v => s + v ^ 2) 0; x.sum = 0 ∧ y.sum = 0 ∧ 0 < norm x ∧ 0 < norm y ∧ 1 * q x = 2 * norm x ∧ 3 * q y = 8 * norm y ∧ (2 : Nat) * 3 < 8 * 1 :=
  PEqualNP.Outside.L_lib_8936_aux.main
