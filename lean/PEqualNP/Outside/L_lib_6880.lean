import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6880 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((584959956 : Nat) + (2759614815 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((584959956 : Nat) + (2759614815 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((584959956 : Nat) + (2759614815 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((584959956 : Nat) + (2759614815 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([45, 63, 29, 9, 40, 53, 58, 33, 51, 16, 23, 15, 10, 46, 54] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 47, 13, 13, 41, 37, 41, 37, 37, 0, 5, 13, 11, 44, 37, 47, 0, 31, 11, 41, 55, 59, 37, 55, 17, 31, 31, 11, 47, 55, 13, 31, 0, 13, 12, 21, 24, 1, 17, 17, 21, 13, 11, 12, 21, 13, 11, 13, 0, 41, 1, 11, 1, 1, 0, 1, 11, 11, 11, 0, 41, 41, 12, 41, 0, 37, 42, 41, 41, 0, 0, 11, 42, 42, 42, 37, 55, 21, 1, 37, 0, 48, 37, 49, 17, 21, 5, 0, 37, 55, 41, 59, 24, 11, 42, 48, 0, 41, 59, 24, 26, 11, 26, 42, 62, 37, 37, 1, 1, 41, 37, 41, 0, 49, 0, 1, 1, 0, 37, 37, 37, 55, 17, 1, 41, 49, 59, 49, 0, 17, 55, 3, 3, 39, 55, 0, 17, 17, 0, 0, 17, 24, 0, 17, 0, 17, 0, 0, 0, 48, 5, 31, 21, 1, 0, 21, 26, 1, 55, 17, 0, 31, 3, 30, 55, 13, 31, 13, 11, 11, 5, 11, 1, 3, 0, 31, 0, 11, 47, 30, 11, 11, 11, 11, 42, 0, 26, 0, 3, 0, 3, 11, 0, 42, 26, 44, 47, 12, 11, 42, 37, 42, 37, 39, 0, 30, 47, 42, 0, 62, 37, 55, 21, 0, 42, 55, 62, 37, 55, 48, 55, 30, 26, 62, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
