import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_15918 : ∀ (n k : ℕ) (P : (Fin n → ZMod 3) → Prop) (u v : Fin k → Fin n) (s : Fin k → ZMod 3),
  ((¬ ∃ c : Fin n → ZMod 3, P c ∧ ∀ j : Fin k, c (v j) - c (u j) = s j) →
    ∀ c : Fin n → ZMod 3, P c → ∃ j : Fin k, c (v j) - c (u j) ≠ s j) ∧
  (∀ (a b : Fin n) (s0 : ZMod 3),
    (∃ c : Fin n → ZMod 3, P c) ↔
    ((∃ c : Fin n → ZMod 3, P c ∧ c b - c a = s0) ∨
     (∃ c : Fin n → ZMod 3, P c ∧ (c b - c a = s0 + 1 ∨ c b - c a = s0 + 2)))) ∧
  (∀ (k1 : ℕ) (h : k1 ≤ k),
    (¬ ∃ c : Fin n → ZMod 3, P c ∧ ∀ j : Fin k1, c (v ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩) - c (u ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩) = s ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩) →
    ¬ ∃ c : Fin n → ZMod 3, P c ∧ ∀ j : Fin k, c (v j) - c (u j) = s j) := by
  classical
  intro n k P u v s
  refine ⟨?_, ?_, ?_⟩
  · intro inconsistent c hc
    by_contra noViolation
    apply inconsistent
    refine ⟨c, hc, ?_⟩
    intro j
    by_contra violated
    exact noViolation ⟨j, violated⟩
  · intro a b s0
    constructor
    · rintro ⟨c, hc⟩
      have shifts : ∀ d e : ZMod 3, d = e ∨ d = e + 1 ∨ d = e + 2 := by decide +kernel
      rcases shifts (c b - c a) s0 with eq | neq
      · exact Or.inl ⟨c, hc, eq⟩
      · exact Or.inr ⟨c, hc, neq⟩
    · rintro (⟨c, hc, _⟩ | ⟨c, hc, _⟩)
      · exact ⟨c, hc⟩
      · exact ⟨c, hc⟩
  · intro k1 h inconsistent allMerges
    obtain ⟨c, hc, consistent⟩ := allMerges
    exact inconsistent ⟨c, hc, fun j => consistent ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩⟩
