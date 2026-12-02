import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6936 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2247234727 : Nat) + (2381234457 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2247234727 : Nat) + (2381234457 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2247234727 : Nat) + (2381234457 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2247234727 : Nat) + (2381234457 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([12, 35, 36, 46, 2, 40, 7, 20, 24, 31, 1, 49, 54, 59] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 3, 4, 14, 4, 8, 4, 4, 8, 13, 4, 4, 4, 8, 3, 0, 33, 34, 3, 33, 3, 3, 3, 3, 3, 33, 34, 43, 4, 33, 0, 38, 4, 44, 4, 4, 4, 4, 4, 33, 38, 33, 14, 34, 38, 0, 6, 42, 6, 4, 8, 14, 3, 33, 38, 42, 4, 3, 4, 6, 0, 8, 3, 4, 8, 3, 3, 3, 6, 3, 8, 33, 44, 42, 8, 0, 3, 4, 8, 8, 8, 33, 34, 41, 4, 3, 4, 6, 3, 3, 0, 4, 3, 15, 3, 3, 6, 3, 4, 3, 4, 4, 4, 4, 4, 0, 16, 28, 4, 16, 52, 16, 8, 3, 4, 8, 8, 8, 3, 16, 0, 25, 8, 16, 16, 25, 13, 3, 4, 14, 3, 8, 15, 28, 25, 0, 3, 19, 30, 27, 4, 3, 4, 3, 3, 8, 3, 4, 8, 3, 0, 33, 3, 3, 4, 33, 33, 33, 3, 33, 3, 16, 16, 19, 33, 0, 48, 57, 4, 34, 38, 38, 6, 34, 6, 52, 16, 30, 3, 48, 0, 62, 8, 43, 33, 42, 3, 41, 3, 16, 25, 27, 3, 57, 62, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
