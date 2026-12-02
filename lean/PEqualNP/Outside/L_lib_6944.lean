import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6944 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((104541210 : Nat) + (1772611254 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((104541210 : Nat) + (1772611254 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((104541210 : Nat) + (1772611254 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((104541210 : Nat) + (1772611254 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 17 (fun j i => Nat.testBit (([59, 13, 25, 26, 11, 19, 56, 50, 42, 62, 36, 41, 47, 55, 61, 49, 20] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 63, 57, 58, 43, 51, 58, 58, 58, 63, 63, 57, 63, 63, 63, 57, 63, 63, 0, 29, 31, 15, 31, 60, 63, 44, 63, 44, 9, 15, 63, 29, 57, 29, 57, 29, 0, 27, 27, 27, 57, 58, 58, 63, 60, 57, 63, 63, 57, 57, 29, 58, 31, 27, 0, 27, 27, 58, 58, 58, 58, 60, 58, 63, 63, 63, 58, 30, 43, 15, 27, 27, 0, 27, 58, 58, 43, 63, 44, 43, 43, 63, 63, 57, 31, 51, 31, 27, 27, 27, 0, 58, 51, 58, 63, 54, 57, 63, 51, 63, 51, 23, 58, 60, 57, 58, 58, 58, 0, 58, 58, 60, 60, 57, 63, 63, 60, 57, 60, 58, 63, 58, 58, 58, 51, 58, 0, 58, 58, 54, 58, 63, 54, 63, 51, 54, 58, 44, 58, 58, 43, 58, 58, 58, 0, 58, 44, 43, 43, 63, 63, 58, 60, 63, 63, 63, 58, 63, 63, 60, 58, 58, 0, 60, 63, 63, 63, 63, 63, 60, 63, 44, 60, 60, 44, 54, 60, 54, 44, 60, 0, 44, 44, 54, 60, 52, 52, 57, 9, 57, 58, 43, 57, 57, 58, 43, 63, 44, 0, 43, 63, 57, 57, 60, 63, 15, 63, 63, 43, 63, 63, 63, 43, 63, 44, 43, 0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 51, 63, 54, 63, 63, 54, 63, 63, 0, 63, 51, 54, 63, 29, 57, 63, 63, 63, 60, 63, 63, 63, 60, 57, 63, 63, 0, 57, 60, 57, 57, 57, 58, 57, 51, 57, 51, 58, 63, 52, 57, 63, 51, 57, 0, 52, 63, 29, 29, 30, 31, 23, 60, 54, 60, 60, 52, 60, 63, 54, 60, 52, 0] : List Nat).getD (j.val * 17 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
