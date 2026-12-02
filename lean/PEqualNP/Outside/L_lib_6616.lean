import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6616 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3701967098 : Nat) + (597211131 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3701967098 : Nat) + (597211131 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3701967098 : Nat) + (597211131 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3701967098 : Nat) + (597211131 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([28, 42, 52, 16, 26, 56, 61, 11, 47, 32, 51, 1, 23, 4] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 62, 60, 24, 24, 60, 60, 29, 63, 60, 63, 29, 29, 20, 62, 0, 62, 58, 58, 58, 63, 43, 46, 34, 59, 43, 63, 46, 60, 62, 0, 48, 62, 60, 60, 63, 63, 48, 54, 53, 54, 20, 24, 58, 48, 0, 24, 48, 60, 25, 63, 48, 50, 0, 22, 20, 24, 58, 62, 24, 0, 58, 63, 10, 63, 58, 59, 25, 22, 24, 60, 58, 60, 48, 58, 0, 60, 59, 63, 48, 59, 49, 63, 60, 60, 63, 60, 60, 63, 60, 0, 63, 63, 60, 63, 53, 63, 60, 29, 43, 63, 25, 10, 59, 63, 0, 43, 43, 59, 9, 19, 14, 63, 46, 63, 63, 63, 63, 63, 43, 0, 46, 63, 43, 63, 46, 60, 34, 48, 48, 58, 48, 60, 43, 46, 0, 50, 0, 54, 0, 63, 59, 54, 50, 59, 59, 63, 59, 63, 50, 0, 49, 19, 54, 29, 43, 53, 0, 25, 49, 53, 9, 43, 0, 49, 0, 19, 0, 29, 63, 54, 22, 22, 63, 63, 19, 63, 54, 19, 19, 0, 22, 20, 46, 20, 20, 24, 60, 60, 14, 46, 0, 54, 0, 22, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
