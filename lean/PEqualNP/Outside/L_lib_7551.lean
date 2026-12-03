import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7551 : (∀ (n : ℕ) (N : Fin n → Finset (Fin n)) (volt : Fin n → Fin n → ZMod 3) (f : Fin n → ZMod 3),
  (∀ u v, v ∈ N u ↔ u ∈ N v) →
  (∀ u v, v ∈ N u → volt v u = -volt u v) →
  let liftAdj : (Fin n × ZMod 3) → (Fin n × ZMod 3) → Prop := fun p q =>
    q.1 ∈ N p.1 ∧ q.2 = p.2 + volt p.1 q.1;
  let c : (Fin n × ZMod 3) → ZMod 3 := fun p => p.2 + f p.1;
  (∀ p q, liftAdj p q ↔ liftAdj q p) ∧
  ((∀ p q, liftAdj p q → c p ≠ c q) ↔
    (∀ u v, v ∈ N u → f v - f u ≠ -volt u v))) := by
  intro n N volt f hN hv
  dsimp only
  refine ⟨?_, ?_⟩
  · rintro ⟨p1, p2⟩ ⟨q1, q2⟩
    constructor
    · rintro ⟨h, he⟩
      exact ⟨(hN p1 q1).1 h, by linear_combination -he - hv p1 q1 h⟩
    · rintro ⟨h, he⟩
      exact ⟨(hN q1 p1).1 h, by linear_combination -he - hv q1 p1 h⟩
  · constructor
    · intro H u v huv hf
      apply H (u, 0) (v, volt u v) ⟨huv, by simp⟩
      show (0 : ZMod 3) + f u = volt u v + f v
      linear_combination -hf
    · rintro H ⟨p1, p2⟩ ⟨q1, q2⟩ ⟨h, he⟩ hc
      apply H p1 q1 h
      linear_combination -hc - he
