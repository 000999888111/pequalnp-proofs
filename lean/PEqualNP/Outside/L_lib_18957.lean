import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18957 :
    ∀ (k : ℕ) (a b x y : ZMod 3) (p : Fin (2 * k + 2) → ZMod 3),
      a ≠ x → x ≠ b → b ≠ y → y ≠ a →
      p ⟨0, Nat.succ_pos _⟩ ≠ a → p ⟨0, Nat.succ_pos _⟩ ≠ x →
      p ⟨2 * k + 1, Nat.lt_succ_self _⟩ ≠ b → p ⟨2 * k + 1, Nat.lt_succ_self _⟩ ≠ y →
      (∀ i : Fin (2 * k + 1), p i.castSucc ≠ p i.succ) →
      (∀ i : Fin (2 * k + 2), p i ≠ x ∨ p i ≠ y) →
      p ⟨0, Nat.succ_pos _⟩ + p ⟨2 * k + 1, Nat.lt_succ_self _⟩ = x + y := by
  intro k a b x y p hax hxb hby hya h0a h0x h1b h1y hadj hxy
  by_cases hxy' : x = y
  · subst hxy'
    have key0 : ∀ x u w : ZMod 3, u ≠ x → w ≠ x → u ≠ w → w = -x - u := by
      have h : ∀ x u w : Fin 3, u ≠ x → w ≠ x → u ≠ w → w = -x - u := by decide
      exact h
    have key := key0 x
    have hne : ∀ i : Fin (2 * k + 2), p i ≠ x := fun i => by
      rcases hxy i with h | h <;> exact h
    let g : ℕ → ZMod 3 := fun i => if h : i < 2 * k + 2 then p ⟨i, h⟩ else 0
    have step : ∀ i, i < 2 * k + 1 → g (i + 1) = -x - g i := by
      intro i hi
      have h1 : i < 2 * k + 2 := by omega
      have h2 : i + 1 < 2 * k + 2 := by omega
      simp only [g, h1, h2, dite_true]
      have := hadj ⟨i, hi⟩
      exact key _ _ (hne _) (hne _) this
    have odd : ∀ j, j ≤ k → g (2 * j + 1) = -x - g 0 := by
      intro j
      induction j with
      | zero => intro _; exact step 0 (by omega)
      | succ j ih =>
        intro hj
        have e1 := step (2 * j + 2) (by omega)
        have e2 := step (2 * j + 1) (by omega)
        rw [show 2 * (j + 1) + 1 = 2 * j + 2 + 1 by ring, e1,
          show 2 * j + 2 = 2 * j + 1 + 1 by ring, e2, ih (by omega)]
        ring
    have hk := odd k le_rfl
    have g0 : g 0 = p ⟨0, Nat.succ_pos _⟩ := by simp [g]
    have gk : g (2 * k + 1) = p ⟨2 * k + 1, Nat.lt_succ_self _⟩ := by simp [g]
    rw [← g0, ← gk, hk]
    have : (3 : ZMod 3) = 0 := by decide
    linear_combination (-x) * this
  · have L : ∀ x y a q : ZMod 3, x ≠ y → a ≠ x → a ≠ y → q ≠ a → q ≠ x → q = y := by
      have h : ∀ x y a q : Fin 3, x ≠ y → a ≠ x → a ≠ y → q ≠ a → q ≠ x → q = y := by decide
      exact h
    have e0 := L x y a _ hxy' hax hya.symm h0a h0x
    have e1 := L y x b _ (Ne.symm hxy') hby hxb.symm h1b h1y
    rw [e0, e1, add_comm]
