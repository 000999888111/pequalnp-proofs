import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14292 : (∀ c : Fin 8 → ZMod 3,
  c 0 ≠ c 1 → c 1 ≠ c 2 → c 2 ≠ c 7 →
  c 0 ≠ c 3 → c 3 ≠ c 4 → c 4 ≠ c 7 →
  c 0 ≠ c 5 → c 5 ≠ c 6 → c 6 ≠ c 7 →
  c 0 = c 7 →
  c 0 + c 1 + c 2 = 0 ∧
  c 1 + c 2 = c 3 + c 4 ∧ c 3 + c 4 = c 5 + c 6 ∧
  ((c 3 = c 1 ∧ c 4 = c 2) ∨ (c 3 = c 2 ∧ c 4 = c 1)) ∧
  ((c 1 = c 3 ∧ c 2 = c 4) ∨ (c 3 = c 5 ∧ c 4 = c 6) ∨ (c 1 = c 5 ∧ c 2 = c 6))) := by
  intro c
  generalize c 0 = a
  generalize c 1 = b
  generalize c 2 = d
  generalize c 3 = e
  generalize c 4 = f
  generalize c 5 = g
  generalize c 6 = h
  generalize c 7 = i
  revert a b d e f g h i
  set_option synthInstance.maxSize 4096 in
  set_option synthInstance.maxHeartbeats 400000 in
  set_option maxRecDepth 100000 in
  decide +kernel
