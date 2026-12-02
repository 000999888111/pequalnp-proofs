import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6706 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2437780107 : Nat) + (2108459375 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2437780107 : Nat) + (2108459375 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2437780107 : Nat) + (2108459375 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2437780107 : Nat) + (2108459375 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([9, 12, 22, 31, 7, 38, 47, 37, 0, 40, 55, 24, 61, 62, 19, 59] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 13, 30, 29, 13, 46, 45, 45, 8, 41, 63, 25, 57, 63, 27, 57, 13, 0, 30, 30, 14, 46, 46, 45, 8, 44, 63, 8, 45, 46, 30, 63, 30, 30, 0, 30, 23, 54, 63, 54, 20, 54, 54, 30, 63, 54, 23, 63, 29, 30, 30, 0, 23, 63, 63, 63, 30, 63, 63, 30, 63, 63, 27, 63, 13, 14, 23, 23, 0, 39, 39, 39, 6, 46, 39, 30, 63, 63, 23, 63, 46, 46, 54, 63, 39, 0, 46, 39, 36, 46, 54, 54, 63, 54, 54, 63, 45, 46, 63, 63, 39, 46, 0, 45, 46, 46, 63, 63, 63, 63, 63, 63, 45, 45, 54, 63, 39, 39, 45, 0, 36, 45, 39, 57, 45, 63, 49, 63, 8, 8, 20, 30, 6, 36, 46, 36, 0, 8, 54, 8, 57, 54, 17, 57, 41, 44, 54, 63, 46, 46, 46, 45, 8, 0, 63, 8, 57, 46, 57, 57, 63, 63, 54, 63, 39, 54, 63, 39, 54, 63, 0, 63, 63, 63, 23, 63, 25, 8, 30, 30, 30, 54, 63, 57, 8, 8, 63, 0, 57, 30, 27, 57, 57, 45, 63, 63, 63, 63, 63, 45, 57, 57, 63, 57, 0, 63, 63, 63, 63, 46, 54, 63, 63, 54, 63, 63, 54, 46, 63, 30, 63, 0, 63, 63, 27, 30, 23, 27, 23, 54, 63, 49, 17, 57, 23, 27, 63, 63, 0, 27, 57, 63, 63, 63, 63, 63, 63, 63, 57, 57, 63, 57, 63, 63, 27, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
