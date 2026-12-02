import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6414 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1742663386 : Nat) + (3540427756 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1742663386 : Nat) + (3540427756 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1742663386 : Nat) + (3540427756 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1742663386 : Nat) + (3540427756 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([50, 60, 63, 37, 40, 24, 49, 29, 1, 35, 23, 4, 30, 15] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 58, 59, 55, 58, 58, 51, 61, 51, 51, 55, 54, 58, 59, 58, 0, 61, 61, 44, 28, 61, 61, 61, 61, 61, 52, 28, 61, 59, 61, 0, 61, 61, 61, 61, 61, 61, 59, 55, 61, 31, 31, 55, 61, 61, 0, 44, 61, 53, 61, 33, 33, 55, 36, 61, 5, 58, 44, 61, 44, 0, 8, 48, 61, 33, 43, 61, 44, 58, 46, 58, 28, 61, 61, 8, 0, 48, 28, 16, 59, 31, 28, 28, 31, 51, 61, 61, 53, 48, 48, 0, 61, 33, 51, 55, 53, 61, 61, 61, 61, 61, 61, 61, 28, 61, 0, 21, 61, 31, 28, 31, 31, 51, 61, 61, 33, 33, 16, 33, 21, 0, 33, 21, 5, 31, 5, 51, 61, 59, 33, 43, 59, 51, 61, 33, 0, 55, 36, 59, 43, 55, 61, 55, 55, 61, 31, 55, 31, 21, 55, 0, 21, 31, 31, 54, 52, 61, 36, 44, 28, 53, 28, 5, 36, 21, 0, 28, 12, 58, 28, 31, 61, 58, 28, 61, 31, 31, 59, 31, 28, 0, 31, 59, 61, 31, 5, 46, 31, 61, 31, 5, 43, 31, 12, 31, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
