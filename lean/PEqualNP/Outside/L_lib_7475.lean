import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7475 : (let eMinus : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 3), (0, 7), (1, 2), (1, 3), (1, 4), (2, 3), (2, 6), (3, 4), (4, 5), (5, 6), (5, 7), (6, 7)]
let adjMinus : Fin 8 → Fin 8 → Bool :=
  fun u v => eMinus.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))
¬ ∃ c : Fin 8 → Fin 3, ∀ u v : Fin 8, adjMinus u v = true → c u ≠ c v) := by
  intro eMinus adjMinus
  rintro ⟨c, h⟩
  have e01 : (c 0).val ≠ (c 1).val := fun hh => h 0 1 rfl (Fin.ext hh)
  have e03 : (c 0).val ≠ (c 3).val := fun hh => h 0 3 rfl (Fin.ext hh)
  have e07 : (c 0).val ≠ (c 7).val := fun hh => h 0 7 rfl (Fin.ext hh)
  have e12 : (c 1).val ≠ (c 2).val := fun hh => h 1 2 rfl (Fin.ext hh)
  have e13 : (c 1).val ≠ (c 3).val := fun hh => h 1 3 rfl (Fin.ext hh)
  have e14 : (c 1).val ≠ (c 4).val := fun hh => h 1 4 rfl (Fin.ext hh)
  have e23 : (c 2).val ≠ (c 3).val := fun hh => h 2 3 rfl (Fin.ext hh)
  have e26 : (c 2).val ≠ (c 6).val := fun hh => h 2 6 rfl (Fin.ext hh)
  have e34 : (c 3).val ≠ (c 4).val := fun hh => h 3 4 rfl (Fin.ext hh)
  have e45 : (c 4).val ≠ (c 5).val := fun hh => h 4 5 rfl (Fin.ext hh)
  have e56 : (c 5).val ≠ (c 6).val := fun hh => h 5 6 rfl (Fin.ext hh)
  have e57 : (c 5).val ≠ (c 7).val := fun hh => h 5 7 rfl (Fin.ext hh)
  have e67 : (c 6).val ≠ (c 7).val := fun hh => h 6 7 rfl (Fin.ext hh)
  have l0 := (c 0).isLt
  have l1 := (c 1).isLt
  have l2 := (c 2).isLt
  have l3 := (c 3).isLt
  have l4 := (c 4).isLt
  have l5 := (c 5).isLt
  have l6 := (c 6).isLt
  have l7 := (c 7).isLt
  omega
