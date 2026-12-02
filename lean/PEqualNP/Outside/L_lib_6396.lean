import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6396 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3891786550 : Nat) + (113844955 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3891786550 : Nat) + (113844955 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3891786550 : Nat) + (113844955 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3891786550 : Nat) + (113844955 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([2, 58, 48, 36, 45, 57, 24, 33, 51, 54, 20, 12, 29, 30] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 50, 50, 34, 47, 59, 10, 34, 50, 50, 6, 10, 28, 10, 50, 0, 56, 62, 63, 59, 56, 59, 59, 62, 62, 62, 63, 62, 50, 56, 0, 52, 61, 56, 56, 49, 50, 52, 52, 60, 61, 62, 34, 62, 52, 0, 44, 61, 60, 37, 53, 52, 52, 44, 61, 62, 47, 63, 61, 44, 0, 61, 61, 37, 63, 63, 61, 44, 61, 63, 59, 59, 56, 61, 61, 0, 56, 49, 59, 63, 61, 61, 61, 63, 10, 56, 56, 60, 61, 56, 0, 56, 59, 62, 28, 28, 28, 28, 34, 59, 49, 37, 37, 49, 56, 0, 49, 53, 53, 44, 61, 63, 50, 59, 50, 53, 63, 59, 59, 49, 0, 50, 53, 63, 63, 63, 50, 62, 52, 52, 63, 63, 62, 53, 50, 0, 52, 62, 63, 62, 6, 62, 52, 52, 61, 61, 28, 53, 53, 52, 0, 28, 28, 28, 10, 62, 60, 44, 44, 61, 28, 44, 63, 62, 28, 0, 28, 28, 28, 63, 61, 61, 61, 61, 28, 61, 63, 63, 28, 28, 0, 28, 10, 62, 62, 62, 63, 63, 28, 63, 63, 62, 28, 28, 28, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
