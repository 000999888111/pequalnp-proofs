import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14707 : (∀ c : Fin 7 → ZMod 3, (∀ i : Fin 7, c i ≠ c (i + 1)) →
  let n0 : ℕ := (Finset.univ.filter (fun i : Fin 7 => c i = 0)).card;
  let n1 : ℕ := (Finset.univ.filter (fun i : Fin 7 => c i = 1)).card;
  let n2 : ℕ := (Finset.univ.filter (fun i : Fin 7 => c i = 2)).card;
  n0 + n1 + n2 = 7 ∧
  (n0 * n1 * n2 = 9 ∨ n0 * n1 * n2 = 12) ∧
  (n0 * n0 + n1 * n1 + n2 * n2 = 17 ∨ n0 * n0 + n1 * n1 + n2 * n2 = 19)) := by
  decide +kernel
