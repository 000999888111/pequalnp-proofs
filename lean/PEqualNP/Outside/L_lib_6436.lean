import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6436 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3179045907 : Nat) + (1403395054 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3179045907 : Nat) + (1403395054 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3179045907 : Nat) + (1403395054 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3179045907 : Nat) + (1403395054 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([13, 14, 31, 62, 1, 4, 22, 19, 50, 38, 43, 44, 24, 21, 57, 37] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 15, 15, 63, 9, 12, 30, 25, 63, 47, 47, 45, 25, 5, 61, 45, 15, 0, 30, 46, 15, 12, 30, 30, 58, 46, 47, 46, 30, 30, 63, 47, 15, 30, 0, 63, 25, 30, 30, 23, 63, 63, 63, 63, 30, 23, 63, 63, 63, 46, 63, 0, 63, 54, 54, 63, 58, 54, 63, 46, 58, 63, 63, 63, 9, 15, 25, 63, 0, 5, 23, 17, 51, 36, 11, 45, 25, 17, 25, 5, 12, 12, 30, 54, 5, 0, 6, 23, 54, 36, 47, 36, 16, 5, 61, 36, 30, 30, 30, 54, 23, 6, 0, 23, 54, 54, 63, 54, 30, 23, 63, 54, 25, 30, 23, 63, 17, 23, 23, 0, 51, 54, 59, 63, 25, 23, 59, 51, 63, 58, 63, 58, 51, 54, 54, 51, 0, 54, 59, 58, 58, 54, 59, 54, 47, 46, 63, 54, 36, 36, 54, 54, 54, 0, 47, 46, 58, 54, 63, 36, 47, 47, 63, 63, 11, 47, 63, 59, 59, 47, 0, 47, 59, 63, 59, 47, 45, 46, 63, 46, 45, 36, 54, 63, 58, 46, 47, 0, 12, 61, 61, 45, 25, 30, 30, 58, 25, 16, 30, 25, 58, 58, 59, 12, 0, 25, 25, 61, 5, 30, 23, 63, 17, 5, 23, 23, 54, 54, 63, 61, 25, 0, 61, 5, 61, 63, 63, 63, 25, 61, 63, 59, 59, 63, 59, 61, 25, 61, 0, 61, 45, 47, 63, 63, 5, 36, 54, 51, 54, 36, 47, 45, 61, 5, 61, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
