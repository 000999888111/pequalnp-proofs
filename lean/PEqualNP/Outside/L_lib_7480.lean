import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7480

-- Adapted from lean/PEqualNP/Outside/L_lib_7462.lean at 489fc3657de14d6674a6c5f412a4b5060272ee5c.
-- Each vertex has a mask of its true-colored neighbors in the indicated graph.
private def colPlus (v u : Fin 9) : Bool :=
  ([32, 5, 18, 2, 132, 1, 1, 16, 16].getD v.val 0).testBit u.val

private def colMinus (v u : Fin 9) : Bool :=
  ([2, 5, 2, 1, 0, 0, 0, 2, 0].getD v.val 0).testBit u.val

end PEqualNP.Outside.L_lib_7480

open PEqualNP.Outside.L_lib_7480 in
theorem PEqualNP.Outside.L_lib_7480 :
    let ePlus : List (Fin 9 × Fin 9) :=
      [(0, 1), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (2, 8), (3, 6), (3, 7), (4, 7), (4, 8), (5, 6), (7, 8)]
    let eMinus : List (Fin 9 × Fin 9) :=
      [(0, 1), (0, 3), (0, 6), (0, 8), (1, 2), (1, 3), (1, 7), (2, 5), (2, 7), (2, 8), (3, 4), (3, 5), (4, 7), (4, 8), (5, 6), (6, 7)]
    let adjPlus : Fin 9 → Fin 9 → Bool :=
      fun u v => ePlus.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))
    let adjMinus : Fin 9 → Fin 9 → Bool :=
      fun u v => eMinus.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))
    (∀ v : Fin 9, ∃ col : Fin 9 → Bool,
      ∀ u w : Fin 9, adjPlus v u = true → adjPlus v w = true → adjPlus u w = true → col u ≠ col w) ∧
    (∀ v : Fin 9, ∃ col : Fin 9 → Bool,
      ∀ u w : Fin 9, adjMinus v u = true → adjMinus v w = true → adjMinus u w = true → col u ≠ col w) := by
  dsimp only
  refine ⟨fun v => ⟨colPlus v, ?_⟩, fun v => ⟨colMinus v, ?_⟩⟩ <;> revert v <;> decide +kernel
