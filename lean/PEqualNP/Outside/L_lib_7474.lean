import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7474

def col : Fin 8 → Fin 3 := ![0, 1, 2, 2, 1, 0, 2, 0]

end PEqualNP.Outside.L_lib_7474

theorem PEqualNP.Outside.L_lib_7474 : (let ePlus : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (0, 3), (1, 3), (1, 6), (1, 7), (2, 4), (2, 5), (3, 5), (3, 7), (4, 6), (4, 7), (5, 6)]
let adjPlus : Fin 8 → Fin 8 → Bool :=
  fun u v => ePlus.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))
∃ c : Fin 8 → Fin 3, ∀ u v : Fin 8, adjPlus u v = true → c u ≠ c v) := by
  exact ⟨PEqualNP.Outside.L_lib_7474.col, by decide⟩
