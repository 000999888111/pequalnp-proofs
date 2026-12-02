import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6312 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((300932777 : Nat) + (2139832196 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((300932777 : Nat) + (2139832196 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((300932777 : Nat) + (2139832196 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((300932777 : Nat) + (2139832196 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([0, 34, 5, 39, 22, 3, 9, 10, 12, 24, 62, 17, 59, 61] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 32, 4, 38, 20, 2, 8, 8, 8, 8, 54, 1, 50, 53, 32, 0, 38, 38, 54, 35, 35, 2, 46, 50, 54, 50, 50, 63, 4, 38, 0, 37, 20, 1, 13, 13, 13, 29, 63, 1, 63, 53, 38, 38, 37, 0, 54, 35, 47, 47, 47, 63, 63, 53, 63, 63, 20, 54, 20, 54, 0, 6, 31, 30, 30, 30, 54, 20, 63, 63, 2, 35, 1, 35, 6, 0, 1, 2, 13, 27, 63, 1, 35, 63, 8, 35, 13, 47, 31, 1, 0, 8, 13, 25, 63, 25, 27, 29, 8, 2, 13, 47, 30, 2, 8, 0, 8, 26, 46, 27, 27, 63, 8, 46, 13, 47, 30, 13, 13, 8, 0, 8, 46, 29, 63, 29, 8, 50, 29, 63, 30, 27, 25, 26, 8, 0, 30, 25, 27, 29, 54, 54, 63, 63, 54, 63, 63, 46, 46, 30, 0, 63, 63, 63, 1, 50, 1, 53, 20, 1, 25, 27, 29, 25, 63, 0, 27, 53, 50, 50, 63, 63, 63, 35, 27, 27, 63, 27, 63, 27, 0, 63, 53, 63, 53, 63, 63, 63, 29, 63, 29, 29, 63, 53, 63, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
