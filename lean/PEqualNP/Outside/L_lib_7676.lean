import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7676

def Fits (keep : Bool) (a b : Fin 3) : Prop :=
  ∃ x2 x3 x4 : Fin 3, (3 : Nat).testBit a.val = true ∧ (5 : Nat).testBit b.val = true ∧ (6 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x3.val = true ∧ a ≠ x2 ∧ a ≠ x3 ∧ a ≠ x4 ∧ b ≠ x2 ∧ (keep = false ∨ b ≠ x3) ∧ x2 ≠ x4

def fitsDec (keep : Bool) (a b : Fin 3) : Decidable (Fits keep a b) := by
  unfold Fits
  infer_instance

def fitsB (keep : Bool) (a b : Fin 3) : Bool := @decide (Fits keep a b) (fitsDec keep a b)

theorem fits_iff (keep : Bool) (a b : Fin 3) : Fits keep a b ↔ fitsB keep a b = true :=
  (@decide_eq_true_iff (Fits keep a b) (fitsDec keep a b)).symm

set_option maxRecDepth 100000 in
theorem tab : ∀ a b : Fin 3, (fitsB true a b = true ↔ (5 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fitsB false a b = true ∧ ¬ fitsB true a b = true) ↔ (8 : Nat).testBit (3 * a.val + b.val) = true) := by
  decide +kernel

theorem key : ∀ a b : Fin 3, (Fits true a b ↔ (5 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((Fits false a b ∧ ¬ Fits true a b) ↔ (8 : Nat).testBit (3 * a.val + b.val) = true) := by
  intro a b
  simp only [fits_iff]
  exact tab a b

end PEqualNP.Outside.L_lib_7676

theorem PEqualNP.Outside.L_lib_7676 : (let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 : Fin 3, (3 : Nat).testBit a.val = true ∧ (5 : Nat).testBit b.val = true ∧ (6 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x3.val = true ∧ a ≠ x2 ∧ a ≠ x3 ∧ a ≠ x4 ∧ b ≠ x2 ∧ (keep = false ∨ b ≠ x3) ∧ x2 ≠ x4; ∀ a b : Fin 3, (fits true a b ↔ (5 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (8 : Nat).testBit (3 * a.val + b.val) = true)) := by
  intro fits
  exact PEqualNP.Outside.L_lib_7676.key
