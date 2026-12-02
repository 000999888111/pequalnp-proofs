import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

namespace PEqualNP.Outside.L_lib_7459

end PEqualNP.Outside.L_lib_7459

theorem PEqualNP.Outside.L_lib_7459 : (
let ePlus : List (Fin 7 × Fin 7) :=
  [(0, 3), (0, 4), (0, 6), (1, 2), (1, 5), (1, 6), (2, 4), (2, 6), (3, 5), (3, 6), (4, 5)]
let eMinus : List (Fin 7 × Fin 7) :=
  [(0, 1), (0, 2), (0, 6), (1, 2), (1, 6), (2, 5), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6)]
let adjPlus : Fin 7 → Fin 7 → Bool :=
  fun u v => ePlus.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))
let adjMinus : Fin 7 → Fin 7 → Bool :=
  fun u v => eMinus.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))
∀ v : Fin 7,
  ((Finset.univ : Finset (Fin 7)).filter (fun w => adjPlus v w = true)).card =
  ((Finset.univ : Finset (Fin 7)).filter (fun w => adjMinus v w = true)).card
) := by
  decide +kernel
