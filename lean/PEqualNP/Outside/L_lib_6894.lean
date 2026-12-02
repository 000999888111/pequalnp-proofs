import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6894 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3572214652 : Nat) + (2260605247 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3572214652 : Nat) + (2260605247 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3572214652 : Nat) + (2260605247 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3572214652 : Nat) + (2260605247 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([16, 28, 57, 8, 26, 43, 44, 52, 63, 2, 4, 13, 22, 50, 33, 19] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 20, 24, 0, 18, 0, 0, 20, 18, 0, 0, 0, 18, 18, 0, 18, 20, 0, 24, 12, 24, 10, 12, 20, 29, 0, 12, 12, 20, 18, 0, 18, 24, 24, 0, 24, 24, 41, 41, 48, 59, 0, 0, 25, 18, 48, 41, 25, 0, 12, 24, 0, 10, 10, 12, 0, 10, 0, 0, 12, 0, 0, 0, 0, 18, 24, 24, 10, 0, 10, 10, 18, 27, 10, 0, 10, 18, 18, 0, 18, 0, 10, 41, 10, 10, 0, 41, 38, 47, 10, 0, 41, 7, 42, 41, 27, 0, 12, 41, 12, 10, 41, 0, 60, 45, 0, 12, 12, 12, 38, 41, 0, 20, 20, 48, 0, 18, 38, 60, 0, 54, 0, 20, 12, 20, 48, 48, 18, 18, 29, 59, 10, 27, 47, 45, 54, 0, 7, 7, 29, 54, 54, 39, 27, 0, 0, 0, 0, 10, 10, 0, 0, 7, 0, 0, 0, 18, 18, 0, 18, 0, 12, 0, 0, 0, 0, 12, 20, 7, 0, 0, 12, 20, 0, 0, 0, 0, 12, 25, 12, 10, 41, 12, 12, 29, 0, 12, 0, 7, 0, 1, 1, 18, 20, 18, 0, 18, 7, 12, 20, 54, 18, 20, 7, 0, 18, 0, 18, 18, 18, 48, 0, 18, 42, 38, 48, 54, 18, 0, 0, 18, 0, 48, 18, 0, 0, 41, 0, 0, 41, 41, 48, 39, 0, 0, 1, 0, 48, 0, 1, 18, 18, 25, 0, 18, 27, 0, 18, 27, 18, 0, 1, 18, 18, 1, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
