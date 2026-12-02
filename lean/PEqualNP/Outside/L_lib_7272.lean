import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7272 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3680364039 : Nat) + (3673273675 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3680364039 : Nat) + (3673273675 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3680364039 : Nat) + (3673273675 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3680364039 : Nat) + (3673273675 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([35, 38, 19, 42, 44, 53, 57, 1, 2, 13, 14, 24, 48, 22, 63] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 34, 3, 34, 34, 37, 41, 3, 3, 3, 3, 3, 34, 3, 39, 34, 0, 3, 34, 36, 36, 34, 3, 6, 4, 6, 4, 34, 6, 39, 3, 3, 0, 3, 3, 17, 17, 3, 3, 3, 3, 17, 17, 23, 23, 34, 34, 3, 0, 46, 34, 41, 3, 34, 8, 46, 8, 34, 6, 43, 34, 36, 3, 46, 0, 36, 41, 4, 4, 12, 12, 8, 36, 4, 46, 37, 36, 17, 34, 36, 0, 49, 5, 3, 5, 4, 17, 49, 21, 61, 41, 34, 17, 41, 41, 49, 0, 17, 3, 29, 8, 56, 49, 17, 61, 3, 3, 3, 3, 4, 5, 17, 0, 3, 5, 3, 8, 17, 3, 3, 3, 6, 3, 34, 4, 3, 3, 3, 0, 3, 6, 8, 34, 6, 3, 3, 4, 3, 8, 12, 5, 29, 5, 3, 0, 12, 8, 4, 4, 29, 3, 6, 3, 46, 12, 4, 8, 3, 6, 12, 0, 8, 4, 6, 46, 3, 4, 17, 8, 8, 17, 56, 8, 8, 8, 8, 0, 56, 26, 26, 34, 34, 17, 34, 36, 49, 49, 17, 34, 4, 4, 56, 0, 50, 49, 3, 6, 23, 6, 4, 21, 17, 3, 6, 4, 6, 26, 50, 0, 23, 39, 39, 23, 43, 46, 61, 61, 3, 3, 29, 46, 26, 49, 23, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
