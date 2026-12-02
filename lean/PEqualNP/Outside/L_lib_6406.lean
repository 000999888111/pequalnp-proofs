import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6406 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1439854430 : Nat) + (1990687619 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1439854430 : Nat) + (1990687619 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1439854430 : Nat) + (1990687619 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1439854430 : Nat) + (1990687619 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([39, 23, 4, 50, 13, 43, 3, 17, 32, 8, 53, 44, 28, 14] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 7, 38, 54, 47, 47, 35, 51, 38, 47, 37, 47, 63, 47, 7, 0, 21, 54, 31, 63, 19, 21, 54, 31, 21, 63, 31, 31, 38, 21, 0, 54, 12, 47, 7, 21, 36, 12, 52, 36, 12, 12, 54, 54, 54, 0, 63, 59, 51, 51, 34, 56, 54, 56, 56, 54, 47, 31, 12, 63, 0, 47, 15, 29, 37, 12, 37, 12, 29, 15, 47, 63, 47, 59, 47, 0, 35, 59, 42, 42, 63, 47, 63, 47, 35, 19, 7, 51, 15, 35, 0, 19, 35, 0, 51, 47, 31, 15, 51, 21, 21, 51, 29, 59, 19, 0, 16, 25, 21, 56, 29, 31, 38, 54, 36, 34, 37, 42, 35, 16, 0, 0, 52, 36, 56, 42, 47, 31, 12, 56, 12, 42, 0, 25, 0, 0, 56, 12, 12, 12, 37, 21, 52, 54, 37, 63, 51, 21, 52, 56, 0, 52, 52, 63, 47, 63, 36, 56, 12, 47, 47, 56, 36, 12, 52, 0, 12, 12, 63, 31, 12, 56, 29, 63, 31, 29, 56, 12, 52, 12, 0, 12, 47, 31, 12, 54, 15, 47, 15, 31, 42, 12, 63, 12, 12, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
