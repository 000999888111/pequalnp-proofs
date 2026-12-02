import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7460

theorem same : ∀ a b c d : Fin 3, (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ d ∧ b ≠ d) → c = d := by
  decide

end PEqualNP.Outside.L_lib_7460

theorem PEqualNP.Outside.L_lib_7460 : (let eMinus : List (Fin 7 × Fin 7) :=
  [(0, 1), (0, 2), (0, 6), (1, 2), (1, 6), (2, 5), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6)]
let adjMinus : Fin 7 → Fin 7 → Bool :=
  fun u v => eMinus.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))
¬ ∃ c : Fin 7 → Fin 3, ∀ u v : Fin 7, adjMinus u v = true → c u ≠ c v) := by
  dsimp only
  rintro ⟨c, hc⟩
  have h26 := PEqualNP.Outside.L_lib_7460.same (c 0) (c 1) (c 2) (c 6)
    ⟨hc 0 1 (by decide), hc 0 2 (by decide), hc 1 2 (by decide), hc 0 6 (by decide), hc 1 6 (by decide)⟩
  have h56 := PEqualNP.Outside.L_lib_7460.same (c 3) (c 4) (c 5) (c 6)
    ⟨hc 3 4 (by decide), hc 3 5 (by decide), hc 4 5 (by decide), hc 3 6 (by decide), hc 4 6 (by decide)⟩
  exact hc 2 5 (by decide) (h26.trans h56.symm)
