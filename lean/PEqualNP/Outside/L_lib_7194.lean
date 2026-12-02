import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7194 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3393510739 : Nat) + (1509092235 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3393510739 : Nat) + (1509092235 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3393510739 : Nat) + (1509092235 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3393510739 : Nat) + (1509092235 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([18, 25, 49, 1, 59, 40, 45, 35, 55, 60, 4, 10, 31, 46] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 26, 51, 19, 58, 58, 63, 51, 51, 58, 20, 26, 26, 58, 26, 0, 57, 17, 57, 57, 61, 57, 63, 61, 29, 26, 29, 63, 51, 57, 0, 17, 57, 57, 61, 51, 51, 61, 48, 58, 63, 63, 19, 17, 17, 0, 57, 9, 37, 3, 51, 61, 5, 9, 29, 44, 58, 57, 57, 57, 0, 58, 63, 51, 63, 63, 63, 58, 63, 63, 58, 57, 57, 9, 58, 0, 44, 42, 63, 44, 44, 42, 63, 44, 63, 61, 61, 37, 63, 44, 0, 37, 63, 61, 44, 44, 63, 44, 51, 57, 51, 3, 51, 42, 37, 0, 51, 63, 38, 42, 63, 42, 51, 63, 51, 51, 63, 63, 63, 51, 0, 63, 38, 63, 63, 63, 58, 61, 61, 61, 63, 44, 61, 63, 63, 0, 44, 58, 63, 44, 20, 29, 48, 5, 63, 44, 44, 38, 38, 44, 0, 2, 29, 44, 26, 26, 58, 9, 58, 42, 44, 42, 63, 58, 2, 0, 26, 42, 26, 29, 63, 29, 63, 63, 63, 63, 63, 63, 29, 26, 0, 63, 58, 63, 63, 44, 63, 44, 44, 42, 63, 44, 44, 42, 63, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
