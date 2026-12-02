import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6600 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1474066723 : Nat) + (3164224018 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1474066723 : Nat) + (3164224018 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1474066723 : Nat) + (3164224018 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1474066723 : Nat) + (3164224018 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([11, 25, 41, 1, 49, 8, 13, 14, 36, 20, 61, 26, 59, 19] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 27, 9, 9, 57, 10, 15, 15, 47, 31, 57, 27, 27, 27, 27, 0, 57, 17, 57, 9, 29, 31, 57, 29, 57, 27, 57, 27, 9, 57, 0, 9, 57, 40, 9, 47, 40, 57, 57, 57, 57, 57, 9, 17, 9, 0, 17, 9, 9, 15, 37, 21, 57, 27, 57, 17, 57, 57, 57, 17, 0, 57, 57, 62, 53, 53, 57, 57, 57, 17, 10, 9, 40, 9, 57, 0, 9, 10, 40, 16, 57, 10, 57, 27, 15, 29, 9, 9, 57, 9, 0, 15, 37, 29, 29, 31, 57, 31, 15, 31, 47, 15, 62, 10, 15, 0, 46, 6, 62, 10, 62, 31, 47, 57, 40, 37, 53, 40, 37, 46, 0, 4, 53, 62, 62, 54, 31, 29, 57, 21, 53, 16, 29, 6, 4, 0, 53, 16, 62, 21, 57, 57, 57, 57, 57, 57, 29, 62, 53, 53, 0, 62, 57, 57, 27, 27, 57, 27, 57, 10, 31, 10, 62, 16, 62, 0, 27, 27, 27, 57, 57, 57, 57, 57, 57, 62, 62, 62, 57, 27, 0, 27, 27, 27, 57, 17, 17, 27, 31, 31, 54, 21, 57, 27, 27, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
