import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6732 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2983608138 : Nat) + (1761590664 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2983608138 : Nat) + (1761590664 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2983608138 : Nat) + (1761590664 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2983608138 : Nat) + (1761590664 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([6, 62, 18, 17, 20, 23, 24, 48, 59, 39, 3, 10, 44, 61] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 46, 2, 21, 4, 7, 30, 38, 63, 38, 7, 14, 46, 63, 46, 0, 58, 63, 60, 63, 60, 60, 63, 63, 63, 58, 60, 63, 2, 58, 0, 19, 16, 19, 26, 16, 58, 38, 19, 26, 60, 63, 21, 63, 19, 0, 21, 21, 25, 16, 57, 37, 19, 27, 60, 57, 4, 60, 16, 21, 0, 21, 16, 16, 63, 38, 21, 30, 60, 60, 7, 63, 19, 21, 21, 0, 30, 21, 63, 7, 19, 30, 63, 63, 30, 60, 26, 25, 16, 30, 0, 56, 58, 63, 27, 26, 60, 60, 38, 60, 16, 16, 16, 21, 56, 0, 58, 38, 34, 58, 60, 60, 63, 63, 58, 57, 63, 63, 58, 58, 0, 63, 27, 58, 63, 63, 38, 63, 38, 37, 38, 7, 63, 38, 63, 0, 7, 46, 46, 63, 7, 63, 19, 19, 21, 19, 27, 34, 27, 7, 0, 2, 46, 63, 14, 58, 26, 27, 30, 30, 26, 58, 58, 46, 2, 0, 46, 63, 46, 60, 60, 60, 60, 63, 60, 60, 63, 46, 46, 46, 0, 60, 63, 63, 63, 57, 60, 63, 60, 60, 63, 63, 63, 63, 60, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
