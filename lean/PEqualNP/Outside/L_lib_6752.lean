import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6752 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3023803917 : Nat) + (4157716799 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3023803917 : Nat) + (4157716799 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3023803917 : Nat) + (4157716799 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3023803917 : Nat) + (4157716799 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([9, 10, 43, 3, 15, 55, 58, 57, 12, 45, 33, 0, 40, 17, 29] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 11, 41, 11, 13, 59, 59, 41, 13, 41, 41, 8, 41, 25, 25, 11, 0, 42, 11, 14, 59, 42, 59, 14, 46, 42, 8, 42, 27, 30, 41, 42, 0, 11, 11, 59, 59, 59, 46, 41, 41, 42, 42, 59, 59, 11, 11, 11, 0, 11, 51, 59, 59, 14, 41, 1, 1, 42, 1, 27, 13, 14, 11, 11, 0, 39, 59, 59, 14, 13, 41, 14, 46, 27, 13, 59, 59, 59, 51, 39, 0, 59, 59, 53, 53, 53, 53, 59, 53, 53, 59, 42, 59, 59, 59, 59, 0, 59, 46, 59, 59, 50, 42, 59, 59, 41, 59, 59, 59, 59, 59, 59, 0, 41, 41, 49, 49, 41, 49, 25, 13, 14, 46, 14, 14, 53, 46, 41, 0, 13, 41, 8, 8, 25, 13, 41, 46, 41, 41, 13, 53, 59, 41, 13, 0, 41, 41, 41, 53, 13, 41, 42, 41, 1, 41, 53, 59, 49, 41, 41, 0, 1, 41, 49, 53, 8, 8, 42, 1, 14, 53, 50, 49, 8, 41, 1, 0, 8, 1, 25, 41, 42, 42, 42, 46, 59, 42, 41, 8, 41, 41, 8, 0, 49, 41, 25, 27, 59, 1, 27, 53, 59, 49, 25, 53, 49, 1, 49, 0, 25, 25, 30, 59, 27, 13, 53, 59, 25, 13, 13, 53, 25, 41, 25, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
