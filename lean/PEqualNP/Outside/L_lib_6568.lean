import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6568 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2907859914 : Nat) + (2205059311 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2907859914 : Nat) + (2205059311 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2907859914 : Nat) + (2205059311 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2907859914 : Nat) + (2205059311 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([14, 20, 8, 13, 26, 31, 56, 17, 53, 32, 51, 54, 7, 11, 47] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 30, 12, 15, 30, 30, 62, 30, 62, 46, 62, 62, 15, 15, 46, 30, 0, 28, 28, 30, 30, 60, 21, 52, 52, 55, 52, 23, 30, 62, 12, 28, 0, 12, 10, 30, 40, 25, 61, 40, 59, 62, 15, 10, 46, 15, 28, 12, 0, 30, 15, 61, 25, 61, 45, 61, 62, 15, 15, 45, 30, 30, 10, 30, 0, 30, 58, 25, 62, 58, 59, 62, 30, 10, 62, 30, 30, 30, 15, 30, 0, 62, 25, 61, 62, 59, 62, 23, 15, 15, 62, 60, 40, 61, 58, 62, 0, 48, 61, 48, 59, 62, 62, 59, 62, 30, 21, 25, 25, 25, 25, 48, 0, 21, 48, 19, 55, 23, 25, 61, 62, 52, 61, 61, 62, 61, 61, 21, 0, 52, 55, 55, 55, 61, 61, 46, 52, 40, 45, 58, 62, 48, 48, 52, 0, 48, 52, 36, 42, 46, 62, 55, 59, 61, 59, 59, 59, 19, 55, 48, 0, 55, 55, 59, 59, 62, 52, 62, 62, 62, 62, 62, 55, 55, 52, 55, 0, 55, 62, 62, 15, 23, 15, 15, 30, 23, 62, 23, 55, 36, 55, 55, 0, 15, 15, 15, 30, 10, 15, 10, 15, 59, 25, 61, 42, 59, 62, 15, 0, 15, 46, 62, 46, 45, 62, 15, 62, 61, 61, 46, 59, 62, 15, 15, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
