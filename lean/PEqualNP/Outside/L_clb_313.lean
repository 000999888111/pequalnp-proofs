import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_313 : (
  let yes : Fin 6 → Nat := ![1, 1, 13, 3, 6, 0]
  let noPlus : Fin 6 → Nat := ![0, 7, 0, 16, 0, 1]
  let noMinus : Fin 6 → Nat := ![0, 5, 6, 10, 2, 1]
  let moment := fun (a : Fin 6 → Nat) (t : Nat) =>
    Finset.univ.sum (fun j : Fin 6 => a j * j.val.choose t)
  (yes 0 = 1 ∧ noPlus 0 = 0 ∧ noMinus 0 = 0) ∧
  (∀ a ∈ [yes, noPlus, noMinus], moment a 0 = 24 ∧ moment a 1 = 60 ∧ moment a 2 = 58) ∧
  (moment yes 3 = 27 ∧ moment noPlus 3 = 26 ∧ moment noMinus 3 = 28) ∧
  (moment yes 4 = 6 ∧ moment noPlus 4 = 5 ∧ moment noMinus 4 = 7) ∧
  (moment yes 5 = 0 ∧ moment noPlus 5 = 1 ∧ moment noMinus 5 = 1)
  ) := by
  decide +kernel
