import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6410 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3850340759 : Nat) + (76322653 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3850340759 : Nat) + (76322653 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3850340759 : Nat) + (76322653 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3850340759 : Nat) + (76322653 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 17 (fun j i => Nat.testBit (([7, 11, 47, 41, 55, 31, 35, 38, 44, 42, 1, 2, 19, 4, 21, 8, 26] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 3, 39, 45, 39, 23, 39, 39, 46, 46, 5, 6, 23, 6, 23, 14, 27, 3, 0, 43, 43, 63, 27, 43, 46, 46, 43, 9, 10, 27, 14, 27, 10, 27, 39, 43, 0, 45, 63, 63, 43, 46, 46, 46, 45, 46, 63, 46, 63, 46, 63, 45, 43, 45, 0, 63, 63, 43, 46, 45, 43, 33, 43, 59, 45, 61, 9, 59, 39, 63, 63, 63, 0, 63, 39, 54, 63, 63, 53, 54, 23, 54, 53, 63, 63, 23, 27, 63, 63, 63, 0, 63, 63, 63, 63, 27, 27, 27, 28, 23, 28, 27, 39, 43, 43, 43, 39, 63, 0, 39, 46, 43, 33, 3, 3, 39, 53, 43, 59, 39, 46, 46, 46, 54, 63, 39, 0, 46, 46, 39, 6, 54, 6, 54, 46, 62, 46, 46, 46, 45, 63, 63, 46, 46, 0, 46, 45, 46, 63, 12, 61, 12, 62, 46, 43, 46, 43, 63, 63, 43, 46, 46, 0, 43, 10, 59, 46, 63, 10, 10, 5, 9, 45, 33, 53, 27, 33, 39, 45, 43, 0, 3, 3, 5, 5, 9, 27, 6, 10, 46, 43, 54, 27, 3, 6, 46, 10, 3, 0, 3, 6, 23, 10, 10, 23, 27, 63, 59, 23, 27, 3, 54, 63, 59, 3, 3, 0, 23, 23, 27, 27, 6, 14, 46, 45, 54, 28, 39, 6, 12, 46, 5, 6, 23, 0, 5, 12, 28, 23, 27, 63, 61, 53, 23, 53, 54, 61, 63, 5, 23, 23, 5, 0, 28, 28, 14, 10, 46, 9, 63, 28, 43, 46, 12, 10, 9, 10, 27, 12, 28, 0, 10, 27, 27, 63, 59, 63, 27, 59, 62, 62, 10, 27, 10, 27, 28, 28, 10, 0] : List Nat).getD (j.val * 17 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
