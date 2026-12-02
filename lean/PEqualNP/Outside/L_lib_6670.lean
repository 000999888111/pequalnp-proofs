import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6670 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2037786537 : Nat) + (2206142270 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2037786537 : Nat) + (2206142270 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2037786537 : Nat) + (2206142270 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2037786537 : Nat) + (2206142270 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([27, 63, 0, 3, 10, 9, 24, 30, 43, 18, 51, 57, 17, 29, 36] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 59, 26, 19, 26, 25, 26, 31, 59, 26, 59, 59, 25, 31, 62, 59, 0, 62, 59, 62, 61, 62, 62, 59, 62, 59, 61, 61, 61, 62, 26, 62, 0, 2, 2, 1, 16, 26, 32, 16, 32, 32, 16, 25, 32, 19, 59, 2, 0, 11, 11, 26, 31, 11, 19, 19, 59, 19, 31, 39, 26, 62, 2, 11, 0, 11, 26, 26, 11, 26, 59, 59, 26, 31, 46, 25, 61, 1, 11, 11, 0, 25, 31, 11, 26, 59, 25, 25, 25, 45, 26, 62, 16, 26, 26, 25, 0, 26, 59, 26, 59, 25, 25, 25, 60, 31, 62, 26, 31, 26, 31, 26, 0, 62, 26, 62, 62, 31, 31, 62, 59, 59, 32, 11, 11, 11, 59, 62, 0, 59, 59, 59, 59, 61, 47, 26, 62, 16, 19, 26, 26, 26, 26, 59, 0, 19, 59, 19, 31, 38, 59, 59, 32, 19, 59, 59, 59, 62, 59, 19, 0, 59, 19, 61, 55, 59, 61, 32, 59, 59, 25, 25, 62, 59, 59, 59, 0, 25, 61, 61, 25, 61, 16, 19, 26, 25, 25, 31, 59, 19, 19, 25, 0, 25, 32, 31, 61, 25, 31, 31, 25, 25, 31, 61, 31, 61, 61, 25, 0, 61, 62, 62, 32, 39, 46, 45, 60, 62, 47, 38, 55, 61, 32, 61, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
