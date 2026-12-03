import Mathlib.Data.Fintype.Basic

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_7792 : let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 27).filter (fun code => (6 : Nat).testBit b.val && (5 : Nat).testBit ((code / 3) % 3) && (5 : Nat).testBit ((code / 9) % 3) && (a.val != ((code / 1) % 3)) && (!keep || (b.val != ((code / 3) % 3))) && (((code / 1) % 3) != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 9) % 3)) && (((code / 3) % 3) != ((code / 9) % 3)))).length; ∀ a b : Fin 3, ways true a b = (([0, 2, 1, 0, 0, 0, 0, 2, 1] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([0, 2, 2, 0, 0, 0, 0, 2, 2] : List Nat).getD (3 * a.val + b.val) 0) := by
  intro ways
  decide
