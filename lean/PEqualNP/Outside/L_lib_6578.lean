import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6578 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2030798565 : Nat) + (874041161 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2030798565 : Nat) + (874041161 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2030798565 : Nat) + (874041161 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2030798565 : Nat) + (874041161 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([5, 9, 15, 27, 17, 24, 30, 51, 52, 29, 58, 10, 0, 6, 40, 46] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 13, 13, 31, 21, 25, 31, 55, 53, 21, 63, 14, 4, 4, 45, 45, 13, 0, 13, 25, 25, 25, 31, 59, 57, 25, 59, 11, 8, 14, 8, 45, 13, 13, 0, 31, 31, 31, 31, 63, 63, 31, 63, 14, 14, 14, 45, 14, 31, 25, 31, 0, 25, 26, 31, 59, 63, 31, 59, 26, 26, 31, 59, 63, 21, 25, 31, 25, 0, 25, 31, 49, 53, 25, 59, 26, 1, 23, 57, 63, 25, 25, 31, 26, 25, 0, 26, 59, 56, 25, 56, 26, 8, 26, 56, 62, 31, 31, 31, 31, 31, 26, 0, 63, 62, 31, 62, 26, 26, 22, 62, 62, 55, 59, 63, 59, 49, 59, 63, 0, 55, 63, 59, 59, 50, 55, 59, 63, 53, 57, 63, 63, 53, 56, 62, 55, 0, 53, 62, 62, 48, 54, 56, 62, 21, 25, 31, 31, 25, 25, 31, 63, 53, 0, 63, 31, 25, 31, 57, 63, 63, 59, 63, 59, 59, 56, 62, 59, 62, 63, 0, 26, 56, 62, 56, 62, 14, 11, 14, 26, 26, 26, 26, 59, 62, 31, 26, 0, 8, 14, 8, 14, 4, 8, 14, 26, 1, 8, 26, 50, 48, 25, 56, 8, 0, 4, 8, 44, 4, 14, 14, 31, 23, 26, 22, 55, 54, 31, 62, 14, 4, 0, 44, 14, 45, 8, 45, 59, 57, 56, 62, 59, 56, 57, 56, 8, 8, 44, 0, 44, 45, 45, 14, 63, 63, 62, 62, 63, 62, 63, 62, 14, 44, 14, 44, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
