import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7478 : (let ePlus : List (Fin 9 × Fin 9) :=
  [(0, 1), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (2, 8), (3, 6), (3, 7), (4, 7), (4, 8), (5, 6), (7, 8)]
let adjPlus : Fin 9 → Fin 9 → Bool :=
  fun u v => ePlus.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))
∃ c : Fin 9 → Fin 3, ∀ u v : Fin 9, adjPlus u v = true → c u ≠ c v) := by
  dsimp only
  exact ⟨![0, 1, 2, 0, 0, 2, 1, 2, 1], by decide⟩
