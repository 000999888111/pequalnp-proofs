import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6518 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3816002937 : Nat) + (887836762 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3816002937 : Nat) + (887836762 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3816002937 : Nat) + (887836762 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3816002937 : Nat) + (887836762 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([58, 3, 10, 15, 30, 33, 48, 24, 55, 29, 60, 5, 12, 46, 6] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 59, 42, 63, 62, 59, 56, 56, 63, 63, 62, 63, 62, 62, 62, 59, 0, 11, 11, 27, 1, 50, 27, 39, 27, 63, 7, 14, 47, 7, 42, 11, 0, 14, 26, 43, 56, 26, 63, 28, 62, 14, 14, 42, 14, 63, 11, 14, 0, 14, 47, 63, 28, 63, 13, 63, 13, 14, 47, 14, 62, 27, 26, 14, 0, 63, 62, 28, 63, 28, 62, 28, 28, 62, 14, 59, 1, 43, 47, 63, 0, 32, 57, 39, 57, 57, 37, 45, 47, 39, 56, 50, 56, 63, 62, 32, 0, 56, 52, 57, 56, 52, 56, 62, 52, 56, 27, 26, 28, 28, 57, 56, 0, 63, 28, 56, 28, 28, 62, 28, 63, 39, 63, 63, 63, 39, 52, 63, 0, 63, 63, 39, 63, 63, 39, 63, 27, 28, 13, 28, 57, 57, 28, 63, 0, 28, 13, 28, 63, 28, 62, 63, 62, 63, 62, 57, 56, 56, 63, 28, 0, 52, 28, 62, 62, 63, 7, 14, 13, 28, 37, 52, 28, 39, 13, 52, 0, 13, 47, 7, 62, 14, 14, 14, 28, 45, 56, 28, 63, 28, 28, 13, 0, 14, 14, 62, 47, 42, 47, 62, 47, 62, 62, 63, 63, 62, 47, 14, 0, 14, 62, 7, 14, 14, 14, 39, 52, 28, 39, 28, 62, 7, 14, 14, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
