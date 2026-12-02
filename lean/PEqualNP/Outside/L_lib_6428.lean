import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6428 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1413741462 : Nat) + (3287590676 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1413741462 : Nat) + (3287590676 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1413741462 : Nat) + (3287590676 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1413741462 : Nat) + (3287590676 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([2, 7, 16, 1, 11, 26, 42, 50, 22, 4, 8, 45, 14, 56, 63, 52] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 6, 18, 3, 10, 18, 10, 18, 18, 6, 10, 46, 10, 58, 59, 48, 6, 0, 23, 5, 3, 31, 46, 51, 23, 6, 10, 39, 6, 61, 39, 39, 18, 23, 0, 0, 27, 24, 58, 48, 20, 20, 24, 61, 24, 48, 61, 48, 3, 5, 0, 0, 3, 27, 43, 51, 23, 5, 0, 37, 10, 49, 61, 49, 10, 3, 27, 3, 0, 27, 43, 59, 31, 10, 10, 43, 10, 59, 59, 61, 18, 31, 24, 27, 27, 0, 58, 58, 18, 24, 24, 61, 10, 58, 59, 60, 10, 46, 58, 43, 43, 58, 0, 58, 58, 46, 10, 46, 46, 58, 59, 60, 18, 51, 48, 51, 59, 58, 58, 0, 18, 48, 58, 61, 58, 58, 59, 48, 18, 23, 20, 23, 31, 18, 58, 18, 0, 20, 24, 61, 6, 60, 31, 20, 6, 6, 20, 5, 10, 24, 46, 48, 20, 0, 0, 44, 6, 60, 61, 20, 10, 10, 24, 0, 10, 24, 10, 58, 24, 0, 0, 44, 10, 24, 61, 60, 46, 39, 61, 37, 43, 61, 46, 61, 61, 44, 44, 0, 46, 61, 61, 61, 10, 6, 24, 10, 10, 10, 46, 58, 6, 6, 10, 46, 0, 60, 46, 60, 58, 61, 48, 49, 59, 58, 58, 58, 60, 60, 24, 61, 60, 0, 61, 60, 59, 39, 61, 61, 59, 59, 59, 59, 31, 61, 61, 61, 46, 61, 0, 61, 48, 39, 48, 49, 61, 60, 60, 48, 20, 20, 60, 61, 60, 60, 61, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
