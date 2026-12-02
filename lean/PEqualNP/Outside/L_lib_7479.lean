import Mathlib

namespace PEqualNP.Outside.L_lib_7479

private lemma noColors :
    ∀ a b : Fin 3, a ≠ b →
    ∀ d : Fin 3, a ≠ d → b ≠ d →
    ∀ f : Fin 3, d ≠ f →
    ∀ g : Fin 3, a ≠ g → f ≠ g →
    ∀ c : Fin 3, b ≠ c → c ≠ f →
    ∀ h : Fin 3, b ≠ h → c ≠ h → g ≠ h →
    ∀ i : Fin 3, a ≠ i → c ≠ i →
    ∀ e : Fin 3, d ≠ e → e ≠ h → e ≠ i → False := by
  decide

end PEqualNP.Outside.L_lib_7479

theorem PEqualNP.Outside.L_lib_7479 : (let eMinus : List (Fin 9 × Fin 9) :=
  [(0, 1), (0, 3), (0, 6), (0, 8), (1, 2), (1, 3), (1, 7), (2, 5), (2, 7), (2, 8), (3, 4), (3, 5), (4, 7), (4, 8), (5, 6), (6, 7)]
let adjMinus : Fin 9 → Fin 9 → Bool :=
  fun u v => eMinus.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))
¬ ∃ c : Fin 9 → Fin 3, ∀ u v : Fin 9, adjMinus u v = true → c u ≠ c v) := by
  dsimp only
  rintro ⟨c, hc⟩
  exact PEqualNP.Outside.L_lib_7479.noColors
    (c 0) (c 1) (hc 0 1 (by decide))
    (c 3) (hc 0 3 (by decide)) (hc 1 3 (by decide))
    (c 5) (hc 3 5 (by decide))
    (c 6) (hc 0 6 (by decide)) (hc 5 6 (by decide))
    (c 2) (hc 1 2 (by decide)) (hc 2 5 (by decide))
    (c 7) (hc 1 7 (by decide)) (hc 2 7 (by decide)) (hc 6 7 (by decide))
    (c 8) (hc 0 8 (by decide)) (hc 2 8 (by decide))
    (c 4) (hc 3 4 (by decide)) (hc 4 7 (by decide)) (hc 4 8 (by decide))
