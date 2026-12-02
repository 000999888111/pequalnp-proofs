import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6612 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 17 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1765068649 : Nat) + (3852632887 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1765068649 : Nat) + (3852632887 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1765068649 : Nat) + (3852632887 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1765068649 : Nat) + (3852632887 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 18 (fun j i => Nat.testBit (([18, 3, 27, 6, 20, 30, 34, 58, 0, 24, 5, 29, 36, 49, 41, 10, 47, 55] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 2, 19, 2, 16, 22, 2, 26, 2, 16, 1, 16, 2, 16, 1, 2, 2, 19, 2, 0, 19, 2, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 7, 7, 19, 19, 0, 2, 16, 26, 2, 26, 1, 25, 1, 25, 1, 17, 25, 26, 31, 19, 2, 2, 2, 0, 4, 22, 2, 2, 2, 2, 4, 4, 4, 1, 1, 2, 7, 7, 16, 1, 16, 4, 0, 22, 2, 16, 4, 16, 4, 28, 4, 16, 1, 2, 4, 22, 22, 2, 26, 22, 22, 0, 2, 26, 2, 26, 4, 28, 4, 16, 12, 26, 31, 22, 2, 2, 2, 2, 2, 2, 0, 42, 2, 2, 1, 1, 38, 35, 35, 2, 35, 35, 26, 2, 26, 2, 16, 26, 42, 0, 2, 26, 1, 25, 38, 48, 42, 26, 42, 50, 2, 1, 1, 2, 4, 2, 2, 2, 0, 16, 1, 1, 4, 1, 1, 2, 1, 1, 16, 1, 25, 2, 16, 26, 2, 26, 16, 0, 1, 25, 4, 16, 25, 26, 12, 16, 1, 1, 1, 4, 4, 4, 1, 1, 1, 1, 0, 13, 4, 1, 1, 1, 7, 7, 16, 1, 25, 4, 28, 28, 1, 25, 1, 25, 13, 0, 4, 17, 13, 12, 13, 23, 2, 1, 1, 4, 4, 4, 38, 38, 4, 4, 4, 4, 0, 48, 44, 2, 38, 38, 16, 1, 17, 1, 16, 16, 35, 48, 1, 16, 1, 17, 48, 0, 57, 1, 35, 51, 1, 1, 25, 1, 1, 12, 35, 42, 1, 25, 1, 13, 44, 57, 0, 42, 43, 35, 2, 2, 26, 2, 2, 26, 2, 26, 2, 26, 1, 12, 2, 1, 42, 0, 42, 2, 2, 7, 31, 7, 4, 31, 35, 42, 1, 12, 7, 13, 38, 35, 43, 42, 0, 39, 19, 7, 19, 7, 22, 22, 35, 50, 1, 16, 7, 23, 38, 51, 35, 2, 39, 0] : List Nat).getD (j.val * 18 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
