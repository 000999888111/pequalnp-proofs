import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7462

/-- Neighbourhood colourings for the first graph, one bit mask per vertex. -/
def colPlus (v u : Fin 7) : Bool :=
  ([64, 64, 64, 64, 0, 0, 12].getD v.val 0).testBit u.val

/-- Neighbourhood colourings for the second graph, one bit mask per vertex. -/
def colMinus (v u : Fin 7) : Bool :=
  ([68, 68, 2, 96, 96, 16, 18].getD v.val 0).testBit u.val

end PEqualNP.Outside.L_lib_7462

open PEqualNP.Outside.L_lib_7462 in
theorem PEqualNP.Outside.L_lib_7462 :
    let ePlus : List (Fin 7 × Fin 7) :=
      [(0, 3), (0, 4), (0, 6), (1, 2), (1, 5), (1, 6), (2, 4), (2, 6), (3, 5), (3, 6), (4, 5)]
    let eMinus : List (Fin 7 × Fin 7) :=
      [(0, 1), (0, 2), (0, 6), (1, 2), (1, 6), (2, 5), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6)]
    let adjPlus : Fin 7 → Fin 7 → Bool :=
      fun u v => ePlus.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))
    let adjMinus : Fin 7 → Fin 7 → Bool :=
      fun u v => eMinus.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))
    (∀ v : Fin 7, ∃ col : Fin 7 → Bool,
      ∀ u w : Fin 7, adjPlus v u = true → adjPlus v w = true → adjPlus u w = true → col u ≠ col w) ∧
    (∀ v : Fin 7, ∃ col : Fin 7 → Bool,
      ∀ u w : Fin 7, adjMinus v u = true → adjMinus v w = true → adjMinus u w = true → col u ≠ col w) := by
  dsimp only
  refine ⟨fun v => ⟨colPlus v, ?_⟩, fun v => ⟨colMinus v, ?_⟩⟩ <;> revert v <;> decide +kernel
