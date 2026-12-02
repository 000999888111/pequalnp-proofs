import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7020 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3219351441 : Nat) + (348046985 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3219351441 : Nat) + (348046985 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3219351441 : Nat) + (348046985 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
        ∀ i, P j i = P k i → Q j k i = P j i) →
      n ≤ cover.card := by
    intro n P Q hP hQ
    have hin : ∀ j, ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if P j i then 1 else 0) :=
      fun j => (h (P j)).1 (hP j)
    choose f hf hfx using hin
    have hinj : Function.Injective f := by
      intro j k hjk
      by_contra hne
      obtain ⟨hQf, hQa⟩ := hQ j k hne
      have hT : Nat.testBit ((3219351441 : Nat) + (348046985 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
        refine (h (Q j k)).2 ⟨f j, hf j, fun i => ?_⟩
        have e1 := hfx j i
        have e2 := hfx k i
        rw [← hjk] at e2
        by_cases hpq : P j i = P k i
        · rcases e1 with e1 | e1
          · exact Or.inl e1
          · right
            rw [hQa i hpq]
            exact e1
        · rcases e1 with e1 | e1
          · exact Or.inl e1
          · rcases e2 with e2 | e2
            · exact Or.inl e2
            · exfalso
              rw [e1] at e2
              revert hpq e2
              generalize P j i = a
              generalize P k i = b
              cases a <;> cases b <;> decide
      rw [hQf] at hT
      exact Bool.false_ne_true hT
    have hg : Function.Injective (fun j => (⟨f j, hf j⟩ : cover)) :=
      fun j k e => hinj (congrArg Subtype.val e)
    have hle := Fintype.card_le_of_injective _ hg
    simpa [Fintype.card_coe, Fintype.card_fin] using hle
  have hn := key 16 (fun j i => Nat.testBit (([4, 32, 22, 41, 7, 35, 47, 50, 13, 14, 28, 52, 16, 49, 26, 31] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 36, 20, 45, 6, 38, 45, 54, 12, 12, 20, 36, 20, 48, 30, 30, 36, 0, 54, 40, 38, 34, 45, 48, 45, 44, 56, 48, 48, 48, 56, 63, 20, 54, 0, 63, 6, 54, 63, 54, 30, 30, 30, 54, 20, 54, 30, 30, 45, 40, 63, 0, 45, 43, 45, 59, 45, 45, 61, 61, 57, 57, 59, 63, 6, 38, 6, 45, 0, 3, 15, 54, 15, 15, 30, 54, 20, 37, 30, 15, 38, 34, 54, 43, 3, 0, 43, 34, 45, 43, 63, 54, 48, 33, 59, 63, 45, 45, 63, 45, 15, 43, 0, 63, 45, 15, 63, 63, 63, 63, 63, 63, 54, 48, 54, 59, 54, 34, 63, 0, 63, 62, 62, 54, 48, 48, 18, 63, 12, 45, 30, 45, 15, 45, 45, 63, 0, 15, 12, 61, 20, 61, 30, 15, 12, 44, 30, 45, 15, 43, 15, 62, 15, 0, 30, 62, 30, 63, 30, 30, 20, 56, 30, 61, 30, 63, 63, 62, 12, 30, 0, 20, 20, 61, 30, 30, 36, 48, 54, 61, 54, 54, 63, 54, 61, 62, 20, 0, 48, 48, 62, 63, 20, 48, 20, 57, 20, 48, 63, 48, 20, 30, 20, 48, 0, 48, 18, 30, 48, 48, 54, 57, 37, 33, 63, 48, 61, 63, 61, 48, 48, 0, 59, 63, 30, 56, 30, 59, 30, 59, 63, 18, 30, 30, 30, 62, 18, 59, 0, 30, 30, 63, 30, 63, 15, 63, 63, 63, 15, 30, 30, 63, 30, 63, 30, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
