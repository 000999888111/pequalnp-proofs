import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14708 : (∀ c : Fin 6 → ZMod 3, (∀ i : Fin 6, c i ≠ c (i + 1)) →
  let n0 : ℕ := (Finset.univ.filter (fun i : Fin 6 => c i = 0)).card;
  let n1 : ℕ := (Finset.univ.filter (fun i : Fin 6 => c i = 1)).card;
  let n2 : ℕ := (Finset.univ.filter (fun i : Fin 6 => c i = 2)).card;
  let e1 : ZMod 3 := (Finset.univ : Finset (Fin 6)).sum c;
  let p2 : ZMod 3 := (Finset.univ : Finset (Fin 6)).sum (fun i => c i * c i);
  n0 + n1 + n2 = 6 ∧ n0 ≤ 3 ∧ n1 ≤ 3 ∧ n2 ≤ 3 ∧
  (n0 * n1 * n2 = 0 ∨ n0 * n1 * n2 = 6 ∨ n0 * n1 * n2 = 8) ∧
  (e1 = 0 ↔ n0 * n1 * n2 ≠ 6) ∧
  (n0 * n1 * n2 = 8 → e1 = 0 ∧ p2 = 1)) := by
  decide +kernel
