import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7034 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1071106359 : Nat) + (3850375155 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1071106359 : Nat) + (3850375155 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1071106359 : Nat) + (3850375155 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1071106359 : Nat) + (3850375155 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([14, 11, 61, 55, 62, 38, 2, 22, 28, 17, 26, 8, 42, 33] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 10, 60, 54, 46, 46, 10, 30, 30, 31, 30, 12, 46, 47, 10, 0, 59, 59, 59, 47, 10, 31, 31, 19, 10, 10, 10, 35, 60, 59, 0, 53, 60, 60, 60, 60, 60, 57, 60, 60, 60, 57, 54, 59, 53, 0, 54, 54, 54, 54, 60, 53, 59, 60, 59, 53, 46, 59, 60, 54, 0, 54, 54, 54, 60, 60, 30, 60, 46, 60, 46, 47, 60, 54, 54, 0, 34, 54, 60, 54, 54, 46, 46, 35, 10, 10, 60, 54, 54, 34, 0, 6, 30, 19, 10, 10, 34, 35, 30, 31, 60, 54, 54, 54, 6, 0, 30, 21, 30, 30, 54, 54, 30, 31, 60, 60, 60, 60, 30, 30, 0, 21, 30, 12, 60, 60, 31, 19, 57, 53, 60, 54, 19, 21, 21, 0, 19, 9, 59, 49, 30, 10, 60, 59, 30, 54, 10, 30, 30, 19, 0, 10, 10, 59, 12, 10, 60, 60, 60, 46, 10, 30, 12, 9, 10, 0, 10, 9, 46, 10, 60, 59, 46, 46, 34, 54, 60, 59, 10, 10, 0, 35, 47, 35, 57, 53, 60, 35, 35, 54, 60, 49, 59, 9, 35, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
