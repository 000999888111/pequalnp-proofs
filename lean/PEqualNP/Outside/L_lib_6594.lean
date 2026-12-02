import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6594 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3555998045 : Nat) + (2547533615 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3555998045 : Nat) + (2547533615 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3555998045 : Nat) + (2547533615 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3555998045 : Nat) + (2547533615 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([11, 13, 37, 46, 51, 58, 25, 41, 34, 8, 18, 21, 54, 60, 63, 30] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 15, 47, 47, 59, 59, 27, 43, 43, 10, 27, 29, 62, 62, 59, 27, 15, 0, 45, 47, 61, 62, 29, 45, 47, 9, 29, 29, 62, 61, 61, 29, 47, 45, 0, 47, 53, 62, 61, 45, 39, 45, 53, 53, 53, 61, 61, 62, 47, 47, 47, 0, 62, 62, 62, 47, 38, 44, 62, 62, 62, 62, 62, 62, 59, 61, 53, 62, 0, 59, 59, 59, 50, 59, 50, 53, 50, 62, 59, 62, 59, 62, 62, 62, 59, 0, 59, 59, 50, 26, 50, 62, 62, 62, 62, 62, 27, 29, 61, 62, 59, 59, 0, 9, 59, 9, 27, 29, 62, 61, 61, 29, 43, 45, 45, 47, 59, 59, 9, 0, 43, 9, 59, 61, 62, 61, 61, 62, 43, 47, 39, 38, 50, 50, 59, 43, 0, 10, 50, 53, 50, 62, 62, 62, 10, 9, 45, 44, 59, 26, 9, 9, 10, 0, 26, 29, 62, 44, 62, 26, 27, 29, 53, 62, 50, 50, 27, 59, 50, 26, 0, 19, 50, 62, 62, 26, 29, 29, 53, 62, 53, 62, 29, 61, 53, 29, 19, 0, 53, 61, 61, 29, 62, 62, 53, 62, 50, 62, 62, 62, 50, 62, 50, 53, 0, 62, 62, 62, 62, 61, 61, 62, 62, 62, 61, 61, 62, 44, 62, 61, 62, 0, 62, 62, 59, 61, 61, 62, 59, 62, 61, 61, 62, 62, 62, 61, 62, 62, 0, 62, 27, 29, 62, 62, 62, 62, 29, 62, 62, 26, 26, 29, 62, 62, 62, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
