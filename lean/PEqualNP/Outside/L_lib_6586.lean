import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6586 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1104582806 : Nat) + (1122252715 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1104582806 : Nat) + (1122252715 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1104582806 : Nat) + (1122252715 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1104582806 : Nat) + (1122252715 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([24, 2, 11, 17, 42, 57, 32, 35, 45, 12, 20, 50, 53, 62, 7] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 26, 27, 25, 58, 56, 56, 59, 61, 28, 28, 58, 61, 60, 31, 26, 0, 10, 19, 34, 59, 34, 34, 47, 14, 16, 34, 52, 58, 6, 27, 10, 0, 27, 43, 59, 43, 43, 47, 14, 31, 59, 63, 63, 3, 25, 19, 27, 0, 59, 49, 49, 51, 61, 29, 21, 51, 49, 63, 21, 58, 34, 43, 59, 0, 59, 34, 43, 47, 46, 60, 58, 63, 58, 47, 56, 59, 59, 49, 59, 0, 56, 59, 61, 61, 61, 59, 61, 63, 63, 56, 34, 43, 49, 34, 56, 0, 34, 36, 36, 52, 48, 52, 60, 38, 59, 34, 43, 51, 43, 59, 34, 0, 47, 47, 52, 51, 51, 63, 3, 61, 47, 47, 61, 47, 61, 36, 47, 0, 13, 61, 63, 61, 63, 47, 28, 14, 14, 29, 46, 61, 36, 47, 13, 0, 28, 60, 61, 60, 14, 28, 16, 31, 21, 60, 61, 52, 52, 61, 28, 0, 52, 52, 60, 21, 58, 34, 59, 51, 58, 59, 48, 51, 63, 60, 52, 0, 52, 58, 51, 61, 52, 63, 49, 63, 61, 52, 51, 61, 61, 52, 52, 0, 63, 21, 60, 58, 63, 63, 58, 63, 60, 63, 63, 60, 60, 58, 63, 0, 63, 31, 6, 3, 21, 47, 63, 38, 3, 47, 14, 21, 51, 21, 63, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
