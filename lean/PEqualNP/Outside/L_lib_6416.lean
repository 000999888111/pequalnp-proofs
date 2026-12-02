import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6416 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3468437517 : Nat) + (1946062395 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3468437517 : Nat) + (1946062395 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3468437517 : Nat) + (1946062395 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3468437517 : Nat) + (1946062395 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([13, 42, 47, 0, 25, 56, 11, 41, 36, 20, 62, 26, 50, 23] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 46, 45, 12, 29, 45, 15, 45, 45, 29, 63, 29, 63, 29, 46, 0, 46, 40, 59, 58, 10, 40, 46, 58, 58, 58, 58, 63, 45, 46, 0, 46, 63, 63, 15, 45, 46, 63, 63, 63, 63, 63, 12, 40, 46, 0, 24, 48, 10, 40, 4, 16, 58, 24, 48, 22, 29, 59, 63, 24, 0, 24, 9, 9, 48, 29, 63, 24, 59, 29, 45, 58, 63, 48, 24, 0, 59, 40, 48, 48, 58, 58, 58, 63, 15, 10, 15, 10, 9, 59, 0, 9, 46, 29, 63, 10, 59, 15, 45, 40, 45, 40, 9, 40, 9, 0, 45, 48, 63, 59, 59, 63, 45, 46, 46, 4, 48, 48, 46, 45, 0, 4, 46, 58, 48, 39, 29, 58, 63, 16, 29, 48, 29, 48, 4, 0, 28, 28, 48, 22, 63, 58, 63, 58, 63, 58, 63, 63, 46, 28, 0, 58, 58, 63, 29, 58, 63, 24, 24, 58, 10, 59, 58, 28, 58, 0, 58, 22, 63, 58, 63, 48, 59, 58, 59, 59, 48, 48, 58, 58, 0, 22, 29, 63, 63, 22, 29, 63, 15, 63, 39, 22, 63, 22, 22, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
