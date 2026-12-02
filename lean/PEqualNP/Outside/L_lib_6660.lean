import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6660 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3320634246 : Nat) + (1759176542 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3320634246 : Nat) + (1759176542 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3320634246 : Nat) + (1759176542 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3320634246 : Nat) + (1759176542 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([21, 59, 61, 7, 11, 1, 49, 12, 40, 47, 34, 24, 36, 55, 62, 18] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 63, 53, 5, 29, 17, 53, 29, 60, 63, 53, 29, 53, 53, 63, 20, 63, 0, 63, 63, 43, 57, 57, 63, 58, 63, 58, 58, 63, 63, 63, 58, 53, 63, 0, 63, 63, 57, 57, 60, 60, 63, 63, 60, 60, 63, 63, 63, 5, 63, 63, 0, 3, 5, 53, 13, 44, 39, 39, 29, 39, 39, 63, 6, 29, 43, 63, 3, 0, 3, 57, 13, 43, 43, 43, 27, 44, 63, 63, 27, 17, 57, 57, 5, 3, 0, 17, 13, 32, 43, 32, 25, 37, 53, 63, 17, 53, 57, 57, 53, 57, 17, 0, 60, 57, 63, 50, 57, 53, 53, 63, 50, 29, 63, 60, 13, 13, 13, 60, 0, 44, 44, 44, 28, 44, 63, 60, 28, 60, 58, 60, 44, 43, 32, 57, 44, 0, 44, 32, 56, 44, 63, 60, 58, 63, 63, 63, 39, 43, 43, 63, 44, 44, 0, 43, 63, 44, 63, 63, 63, 53, 58, 63, 39, 43, 32, 50, 44, 32, 43, 0, 58, 32, 50, 58, 50, 29, 58, 60, 29, 27, 25, 57, 28, 56, 63, 58, 0, 60, 63, 60, 16, 53, 63, 60, 39, 44, 37, 53, 44, 44, 44, 32, 60, 0, 53, 60, 50, 53, 63, 63, 39, 63, 53, 53, 63, 63, 63, 50, 63, 53, 0, 63, 50, 63, 63, 63, 63, 63, 63, 63, 60, 60, 63, 58, 60, 60, 63, 0, 58, 20, 58, 63, 6, 27, 17, 50, 28, 58, 63, 50, 16, 50, 50, 58, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
