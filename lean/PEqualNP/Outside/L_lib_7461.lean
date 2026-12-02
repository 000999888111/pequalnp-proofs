import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7461 : (let ePlus : List (Fin 7 × Fin 7) :=
  [(0, 3), (0, 4), (0, 6), (1, 2), (1, 5), (1, 6), (2, 4), (2, 6), (3, 5), (3, 6), (4, 5)]
let adjPlus : Fin 7 → Fin 7 → Bool :=
  fun u v => ePlus.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))
∃ c : Fin 7 → Fin 3, ∀ u v : Fin 7, adjPlus u v = true → c u ≠ c v) := by
  dsimp only
  exact ⟨![0, 1, 0, 1, 1, 0, 2], by decide⟩
