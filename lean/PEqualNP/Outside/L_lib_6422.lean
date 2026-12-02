import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6422 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3327007589 : Nat) + (2743007014 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3327007589 : Nat) + (2743007014 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3327007589 : Nat) + (2743007014 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3327007589 : Nat) + (2743007014 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([5, 11, 0, 6, 26, 31, 12, 34, 54, 46, 56, 25, 19, 33] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 15, 4, 7, 29, 29, 13, 39, 55, 39, 60, 29, 23, 1, 15, 0, 10, 15, 27, 27, 15, 43, 62, 43, 59, 27, 27, 43, 4, 10, 0, 4, 24, 29, 4, 32, 48, 38, 48, 24, 16, 32, 7, 15, 4, 0, 14, 23, 14, 38, 38, 38, 62, 29, 23, 39, 29, 27, 24, 14, 0, 27, 28, 58, 62, 62, 58, 27, 27, 59, 29, 27, 29, 23, 27, 0, 29, 62, 62, 62, 62, 29, 27, 59, 13, 15, 4, 14, 28, 29, 0, 38, 62, 14, 60, 29, 29, 36, 39, 43, 32, 38, 58, 62, 38, 0, 38, 38, 58, 59, 35, 35, 55, 62, 48, 38, 62, 62, 62, 38, 0, 62, 62, 62, 55, 55, 39, 43, 38, 38, 62, 62, 14, 38, 62, 0, 62, 62, 62, 43, 60, 59, 48, 62, 58, 62, 60, 58, 62, 62, 0, 24, 59, 48, 29, 27, 24, 29, 27, 29, 29, 59, 62, 62, 24, 0, 27, 1, 23, 27, 16, 23, 27, 27, 29, 35, 55, 62, 59, 27, 0, 35, 1, 43, 32, 39, 59, 59, 36, 35, 55, 43, 48, 1, 35, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
