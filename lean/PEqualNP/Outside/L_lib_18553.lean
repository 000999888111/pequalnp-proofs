import Mathlib

namespace PEqualNP.Outside.L_lib_18553

lemma thirdColor : ∀ a b s : ZMod 3, a ≠ b →
    (a + b + s = 0 ↔ a ≠ s ∧ b ≠ s) := by
  decide +kernel

end PEqualNP.Outside.L_lib_18553

theorem PEqualNP.Outside.L_lib_18553 :
    (∀ a b s : ZMod 3, a ≠ b → ((a + b + s = 0) ↔ (a ≠ s ∧ b ≠ s))) ∧
    (∀ a b : ZMod 3, a ≠ b → ∃ s : ZMod 3, (a ≠ s ∧ b ≠ s) ∧ ∀ t : ZMod 3, (a ≠ t ∧ b ≠ t) → t = s) ∧
    (∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (volt : Fin n → Fin n → ZMod 3) (c : Fin n → ZMod 3) (k : ZMod 3),
      (∀ u v : Fin n, adj u v = true → c v - c u + volt u v ≠ 0) ↔
      (∀ u v : Fin n, adj u v = true → (c v + k) - (c u + k) + volt u v ≠ 0)) ∧
    (∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3) (s k : ZMod 3), s ≠ 0 →
      ((∀ u v : Fin n, adj u v = true → c v ≠ c u) ↔
       (∀ u v : Fin n, adj u v = true → s * c v + k ≠ s * c u + k))) ∧
    (((1 : ZMod 3) - (0 : ZMod 3) + (1 : ZMod 3) ≠ 0) ∧ (2 * (1 : ZMod 3) - 2 * (0 : ZMod 3) + (1 : ZMod 3) = 0)) := by
  refine ⟨PEqualNP.Outside.L_lib_18553.thirdColor, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have hsum : a + b + -(a + b) = 0 := add_neg_cancel _
    refine ⟨-(a + b), (PEqualNP.Outside.L_lib_18553.thirdColor a b _ hab).mp hsum, ?_⟩
    intro t ht
    exact add_left_cancel ((PEqualNP.Outside.L_lib_18553.thirdColor a b t hab).mpr ht |>.trans hsum.symm)
  · intro n adj volt c k
    have shift (u v : Fin n) : (c v + k) - (c u + k) = c v - c u := by ring
    simp only [shift]
  · intro n adj c s k hs
    constructor
    · intro h u v hadj heq
      exact h u v hadj (mul_left_cancel₀ hs (add_right_cancel heq))
    · intro h u v hadj heq
      apply h u v hadj
      rw [heq]
  · decide
