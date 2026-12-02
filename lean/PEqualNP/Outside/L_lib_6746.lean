import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6746 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3723761871 : Nat) + (1536984759 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3723761871 : Nat) + (1536984759 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3723761871 : Nat) + (1536984759 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3723761871 : Nat) + (1536984759 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([12, 42, 47, 11, 41, 59, 37, 0, 50, 56, 52, 62, 21, 6, 55, 26] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 46, 46, 15, 45, 63, 45, 8, 58, 44, 44, 46, 29, 14, 63, 14, 46, 0, 46, 43, 43, 58, 46, 40, 58, 58, 58, 58, 63, 46, 63, 58, 46, 46, 0, 43, 45, 63, 45, 46, 63, 63, 63, 63, 63, 46, 63, 63, 15, 43, 43, 0, 43, 43, 45, 10, 58, 58, 63, 63, 29, 15, 63, 10, 45, 43, 45, 43, 0, 43, 45, 40, 58, 40, 61, 63, 61, 46, 63, 58, 63, 58, 63, 43, 43, 0, 63, 58, 58, 58, 63, 63, 63, 63, 63, 58, 45, 46, 45, 45, 45, 63, 0, 5, 54, 61, 53, 63, 53, 38, 53, 63, 8, 40, 46, 10, 40, 58, 5, 0, 48, 48, 48, 58, 17, 4, 54, 16, 58, 58, 63, 58, 58, 58, 54, 48, 0, 58, 54, 58, 54, 54, 54, 58, 44, 58, 63, 58, 40, 58, 61, 48, 58, 0, 48, 58, 61, 58, 63, 58, 44, 58, 63, 63, 61, 63, 53, 48, 54, 48, 0, 54, 53, 54, 54, 58, 46, 58, 63, 63, 63, 63, 63, 58, 58, 58, 54, 0, 63, 54, 63, 58, 29, 63, 63, 29, 61, 63, 53, 17, 54, 61, 53, 63, 0, 5, 53, 29, 14, 46, 46, 15, 46, 63, 38, 4, 54, 58, 54, 54, 5, 0, 54, 14, 63, 63, 63, 63, 63, 63, 53, 54, 54, 63, 54, 63, 53, 54, 0, 63, 14, 58, 63, 10, 58, 58, 63, 16, 58, 58, 58, 58, 29, 14, 63, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
