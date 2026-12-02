import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6696 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3909017108 : Nat) + (1321593226 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3909017108 : Nat) + (1321593226 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3909017108 : Nat) + (1321593226 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3909017108 : Nat) + (1321593226 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([40, 9, 33, 45, 48, 57, 12, 17, 29, 10, 20, 39, 58, 46, 18, 27] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 8, 32, 41, 32, 41, 8, 0, 8, 8, 0, 32, 42, 42, 0, 8, 8, 0, 1, 13, 0, 25, 8, 1, 13, 8, 0, 1, 8, 8, 0, 25, 32, 1, 0, 37, 32, 41, 0, 1, 1, 0, 0, 37, 32, 32, 0, 1, 41, 13, 37, 0, 32, 41, 13, 1, 13, 8, 5, 37, 41, 44, 0, 13, 32, 0, 32, 32, 0, 49, 0, 16, 16, 0, 16, 32, 56, 32, 16, 16, 41, 25, 41, 41, 49, 0, 8, 25, 25, 8, 16, 37, 56, 41, 16, 25, 8, 8, 0, 13, 0, 8, 0, 0, 13, 8, 28, 5, 8, 44, 0, 8, 0, 1, 1, 1, 16, 25, 0, 0, 25, 0, 16, 1, 16, 0, 16, 25, 8, 13, 1, 13, 16, 25, 13, 25, 0, 8, 28, 5, 24, 13, 16, 25, 8, 8, 0, 8, 0, 8, 8, 0, 8, 0, 0, 3, 26, 42, 26, 26, 0, 0, 0, 5, 16, 16, 28, 16, 28, 0, 0, 5, 16, 6, 16, 16, 32, 1, 37, 37, 32, 37, 5, 1, 5, 3, 5, 0, 34, 38, 3, 3, 42, 8, 32, 41, 56, 56, 8, 16, 24, 26, 16, 34, 0, 42, 26, 26, 42, 8, 32, 44, 32, 41, 44, 0, 13, 42, 6, 38, 42, 0, 6, 26, 0, 0, 0, 0, 16, 16, 0, 16, 16, 26, 16, 3, 26, 6, 0, 26, 8, 25, 1, 13, 16, 25, 8, 25, 25, 26, 16, 3, 26, 26, 26, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
