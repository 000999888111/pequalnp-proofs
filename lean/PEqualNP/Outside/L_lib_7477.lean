import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7477 : (let ePlus : List (Fin 9 × Fin 9) :=
  [(0, 1), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (2, 8), (3, 6), (3, 7), (4, 7), (4, 8), (5, 6), (7, 8)]
let eMinus : List (Fin 9 × Fin 9) :=
  [(0, 1), (0, 3), (0, 6), (0, 8), (1, 2), (1, 3), (1, 7), (2, 5), (2, 7), (2, 8), (3, 4), (3, 5), (4, 7), (4, 8), (5, 6), (6, 7)]
let adjPlus : Fin 9 → Fin 9 → Bool :=
  fun u v => ePlus.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))
let adjMinus : Fin 9 → Fin 9 → Bool :=
  fun u v => eMinus.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))
∀ v : Fin 9,
  ((Finset.univ : Finset (Fin 9)).filter (fun w => adjPlus v w = true)).card =
  ((Finset.univ : Finset (Fin 9)).filter (fun w => adjMinus v w = true)).card) := by
  decide
