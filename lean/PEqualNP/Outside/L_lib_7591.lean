import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7591 : ((∀ c : Fin 3 → ZMod 3, ∀ w01 w12 w20 : ZMod 3,
  (c 1 - c 0 - w01) + (c 2 - c 1 - w12) + (c 0 - c 2 - w20) = -(w01 + w12 + w20)) ∧
(∀ c : Fin 4 → ZMod 3, ∀ w01 w12 w23 w30 : ZMod 3,
  (c 1 - c 0 - w01) + (c 2 - c 1 - w12) + (c 3 - c 2 - w23) + (c 0 - c 3 - w30) =
    -(w01 + w12 + w23 + w30)) ∧
(let E3 : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2), (2, 0)};
  ∀ x : Fin 3,
    E3.sum (fun p => if p.2 = x then (1 : ZMod 3) else (0 : ZMod 3)) =
    E3.sum (fun p => if p.1 = x then (1 : ZMod 3) else (0 : ZMod 3)))) := by
  refine ⟨fun c w01 w12 w20 => by ring, fun c w01 w12 w23 w30 => by ring, ?_⟩
  intro E3 x
  fin_cases x <;> decide
