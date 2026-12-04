import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_18532 :
    (∀ (alpha cx cy cz : ZMod 3), alpha ≠ 0 → alpha * cx + alpha * cy + alpha * cz = 0 →
      (cx = cy ∧ cy = cz) ∨ (cx ≠ cy ∧ cx ≠ cz ∧ cy ≠ cz)) ∧
    (∀ (alpha cx cy : ZMod 3), alpha ≠ 0 → alpha * cx - alpha * cy = 0 → cx = cy) ∧
    (∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3),
      (∀ u v : Fin n, adj u v = true → c u ≠ c v) →
      ∀ (alpha : ZMod 3) (x y z w : Fin n),
        alpha ≠ 0 → alpha * c x + alpha * c y + alpha * c z = 0 → adj x y = true →
        (c x ≠ c z ∧ c y ≠ c z) ∧
        (adj w x = true → adj w z = true → c w = c y)) := by
  have h1 : ∀ (alpha cx cy cz : ZMod 3), alpha ≠ 0 → alpha * cx + alpha * cy + alpha * cz = 0 →
      (cx = cy ∧ cy = cz) ∨ (cx ≠ cy ∧ cx ≠ cz ∧ cy ≠ cz) := by
    have h : ∀ (alpha cx cy cz : Fin 3), alpha ≠ 0 → alpha * cx + alpha * cy + alpha * cz = 0 →
      (cx = cy ∧ cy = cz) ∨ (cx ≠ cy ∧ cx ≠ cz ∧ cy ≠ cz) := by decide
    exact h
  have h2 : ∀ (alpha cx cy : ZMod 3), alpha ≠ 0 → alpha * cx - alpha * cy = 0 → cx = cy := by
    have h : ∀ (alpha cx cy : Fin 3), alpha ≠ 0 → alpha * cx - alpha * cy = 0 → cx = cy := by decide
    exact h
  have h3 : ∀ (a b d q : ZMod 3), a ≠ b → a ≠ d → b ≠ d → q ≠ a → q ≠ d → q = b := by
    have h : ∀ (a b d q : Fin 3), a ≠ b → a ≠ d → b ≠ d → q ≠ a → q ≠ d → q = b := by
      intro a b d q h1 h2 h3 h4 h5
      have := a.isLt; have := b.isLt; have := d.isLt; have := q.isLt
      simp only [ne_eq, Fin.ext_iff] at *; omega
    exact h
  refine ⟨h1, h2, ?_⟩
  intro n adj c hp alpha x y z w ha hs hxy
  have hne := hp x y hxy
  rcases h1 alpha (c x) (c y) (c z) ha hs with ⟨e1, _⟩ | ⟨d1, d2, d3⟩
  · exact absurd e1 hne
  · refine ⟨⟨d2, d3⟩, fun hwx hwz => h3 _ _ _ _ d1 d2 d3 (hp w x hwx) (hp w z hwz)⟩
