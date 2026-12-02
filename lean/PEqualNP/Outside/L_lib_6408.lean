import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6408 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3292274029 : Nat) + (2051046955 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3292274029 : Nat) + (2051046955 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3292274029 : Nat) + (2051046955 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3292274029 : Nat) + (2051046955 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([6, 20, 5, 31, 54, 12, 0, 26, 19, 46, 11, 33, 59, 61] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 22, 7, 23, 38, 14, 4, 22, 23, 38, 15, 39, 63, 63, 22, 0, 4, 29, 52, 28, 16, 28, 23, 52, 29, 53, 63, 53, 7, 4, 0, 29, 55, 13, 4, 29, 23, 47, 15, 1, 63, 53, 23, 29, 29, 0, 63, 29, 29, 27, 27, 63, 27, 63, 63, 63, 38, 52, 55, 63, 0, 52, 52, 58, 55, 38, 63, 55, 63, 63, 14, 28, 13, 29, 52, 0, 4, 28, 29, 14, 15, 40, 63, 29, 4, 16, 4, 29, 52, 4, 0, 24, 17, 40, 9, 1, 58, 56, 22, 28, 29, 27, 58, 28, 24, 0, 27, 58, 27, 58, 58, 63, 23, 23, 23, 27, 55, 29, 17, 27, 0, 63, 27, 51, 51, 63, 38, 52, 47, 63, 38, 14, 40, 58, 63, 0, 47, 47, 63, 63, 15, 29, 15, 27, 63, 15, 9, 27, 27, 47, 0, 9, 27, 63, 39, 53, 1, 63, 55, 40, 1, 58, 51, 47, 9, 0, 51, 53, 63, 63, 63, 63, 63, 63, 58, 58, 51, 63, 27, 51, 0, 63, 63, 53, 53, 63, 63, 29, 56, 63, 63, 63, 63, 53, 63, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
