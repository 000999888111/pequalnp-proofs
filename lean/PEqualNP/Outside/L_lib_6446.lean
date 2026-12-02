import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6446 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1130781290 : Nat) + (783726703 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1130781290 : Nat) + (783726703 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1130781290 : Nat) + (783726703 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1130781290 : Nat) + (783726703 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([24, 52, 55, 12, 18, 30, 38, 58, 32, 43, 9, 45, 57, 5] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 16, 16, 8, 16, 26, 0, 26, 0, 8, 8, 8, 56, 0, 16, 0, 54, 4, 16, 20, 36, 48, 36, 36, 0, 36, 48, 4, 16, 54, 0, 4, 19, 23, 39, 51, 36, 39, 7, 39, 51, 7, 8, 4, 4, 0, 0, 28, 4, 8, 0, 8, 8, 13, 8, 4, 16, 16, 19, 0, 0, 26, 2, 26, 0, 2, 0, 0, 16, 0, 26, 20, 23, 28, 26, 0, 46, 26, 0, 10, 8, 13, 26, 4, 0, 36, 39, 4, 2, 46, 0, 42, 36, 39, 0, 36, 36, 4, 26, 48, 51, 8, 26, 26, 42, 0, 40, 42, 8, 40, 56, 0, 0, 36, 36, 0, 0, 0, 36, 40, 0, 40, 0, 36, 40, 0, 8, 36, 39, 8, 2, 10, 39, 42, 40, 0, 41, 41, 41, 7, 8, 0, 7, 8, 0, 8, 0, 8, 0, 41, 0, 13, 41, 13, 8, 36, 39, 13, 0, 13, 36, 40, 36, 41, 13, 0, 41, 13, 56, 48, 51, 8, 16, 26, 36, 56, 40, 41, 41, 41, 0, 13, 0, 4, 7, 4, 0, 4, 4, 0, 0, 7, 13, 13, 13, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
