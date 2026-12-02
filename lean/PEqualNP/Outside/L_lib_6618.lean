import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6618 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((379557612 : Nat) + (1774203501 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((379557612 : Nat) + (1774203501 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((379557612 : Nat) + (1774203501 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((379557612 : Nat) + (1774203501 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([56, 59, 15, 5, 32, 61, 41, 25, 44, 28, 62, 55, 16, 10, 35, 6] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 57, 8, 0, 40, 57, 40, 24, 40, 24, 58, 48, 24, 8, 33, 0, 57, 0, 11, 1, 33, 57, 43, 27, 40, 24, 58, 51, 24, 11, 43, 11, 8, 11, 0, 13, 0, 13, 11, 11, 13, 13, 14, 31, 0, 11, 11, 14, 0, 1, 13, 0, 0, 13, 1, 1, 4, 4, 4, 21, 0, 0, 1, 4, 40, 33, 0, 0, 0, 33, 33, 0, 36, 0, 36, 33, 0, 0, 33, 0, 57, 57, 13, 13, 33, 0, 57, 29, 60, 29, 60, 53, 21, 8, 33, 4, 40, 43, 11, 1, 33, 57, 0, 57, 40, 8, 40, 33, 0, 8, 33, 0, 24, 27, 11, 1, 0, 29, 57, 0, 8, 24, 24, 21, 24, 8, 1, 0, 40, 40, 13, 4, 36, 60, 40, 8, 0, 60, 46, 36, 0, 8, 33, 4, 24, 24, 13, 4, 0, 29, 8, 24, 60, 0, 30, 21, 24, 8, 0, 4, 58, 58, 14, 4, 36, 60, 40, 24, 46, 30, 0, 63, 22, 14, 39, 14, 48, 51, 31, 21, 33, 53, 33, 21, 36, 21, 63, 0, 21, 11, 39, 22, 24, 24, 0, 0, 0, 21, 0, 24, 0, 24, 22, 21, 0, 0, 0, 0, 8, 11, 11, 0, 0, 8, 8, 8, 8, 8, 14, 11, 0, 0, 11, 14, 33, 43, 11, 1, 33, 33, 33, 1, 33, 0, 39, 39, 0, 11, 0, 39, 0, 11, 14, 4, 0, 4, 0, 0, 4, 4, 14, 22, 0, 14, 39, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
