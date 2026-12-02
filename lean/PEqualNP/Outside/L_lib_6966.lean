import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6966 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3933649031 : Nat) + (2505046862 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3933649031 : Nat) + (2505046862 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3933649031 : Nat) + (2505046862 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3933649031 : Nat) + (2505046862 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([7, 20, 30, 63, 11, 25, 1, 2, 54, 46, 41, 12, 51, 58, 60] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 23, 23, 55, 3, 23, 5, 6, 55, 39, 39, 14, 55, 62, 62, 23, 0, 28, 62, 28, 28, 16, 16, 52, 62, 61, 28, 55, 62, 52, 23, 28, 0, 62, 26, 28, 28, 26, 62, 62, 62, 28, 62, 62, 62, 55, 62, 62, 0, 59, 61, 61, 62, 62, 62, 61, 62, 59, 62, 62, 3, 28, 26, 59, 0, 9, 9, 10, 62, 42, 9, 14, 59, 59, 62, 23, 28, 28, 61, 9, 0, 9, 26, 62, 62, 57, 28, 59, 59, 61, 5, 16, 28, 61, 9, 9, 0, 3, 55, 42, 9, 9, 19, 59, 61, 6, 16, 26, 62, 10, 26, 3, 0, 6, 42, 42, 14, 19, 42, 62, 55, 52, 62, 62, 62, 62, 55, 6, 0, 62, 62, 62, 55, 62, 62, 39, 62, 62, 62, 42, 62, 42, 42, 62, 0, 42, 14, 62, 62, 62, 39, 61, 62, 61, 9, 57, 9, 42, 62, 42, 0, 9, 59, 59, 61, 14, 28, 28, 62, 14, 28, 9, 14, 62, 14, 9, 0, 62, 62, 28, 55, 55, 62, 59, 59, 59, 19, 19, 55, 62, 59, 62, 0, 59, 62, 62, 62, 62, 62, 59, 59, 59, 42, 62, 62, 59, 62, 59, 0, 62, 62, 52, 62, 62, 62, 61, 61, 62, 62, 62, 61, 28, 62, 62, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
