import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6528 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3581730405 : Nat) + (1006209168 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3581730405 : Nat) + (1006209168 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3581730405 : Nat) + (1006209168 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3581730405 : Nat) + (1006209168 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([0, 5, 9, 36, 19, 48, 47, 59, 61, 55, 31, 12, 20, 24, 10] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 4, 8, 32, 17, 32, 46, 58, 49, 50, 29, 8, 16, 16, 8, 4, 0, 13, 37, 23, 49, 45, 63, 45, 37, 29, 13, 4, 29, 13, 8, 13, 0, 45, 27, 49, 45, 41, 45, 63, 29, 13, 29, 25, 8, 32, 37, 45, 0, 50, 32, 46, 63, 45, 38, 63, 44, 4, 44, 46, 17, 23, 27, 50, 0, 50, 63, 27, 63, 23, 27, 29, 23, 27, 27, 32, 49, 49, 32, 50, 0, 63, 58, 49, 50, 63, 44, 16, 16, 58, 46, 45, 45, 46, 63, 63, 0, 63, 63, 63, 63, 46, 63, 63, 46, 58, 63, 41, 63, 27, 58, 63, 0, 63, 63, 63, 63, 63, 58, 58, 49, 45, 45, 45, 63, 49, 63, 63, 0, 63, 63, 45, 29, 29, 63, 50, 37, 63, 38, 23, 50, 63, 63, 63, 0, 63, 63, 23, 63, 63, 29, 29, 29, 63, 27, 63, 63, 63, 63, 63, 0, 29, 29, 29, 27, 8, 13, 13, 44, 29, 44, 46, 63, 45, 63, 29, 0, 4, 8, 8, 16, 4, 29, 4, 23, 16, 63, 63, 29, 23, 29, 4, 0, 16, 16, 16, 29, 25, 44, 27, 16, 63, 58, 29, 63, 29, 8, 16, 0, 8, 8, 13, 8, 46, 27, 58, 46, 58, 63, 63, 27, 8, 16, 8, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
