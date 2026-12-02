import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6784 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4119563149 : Nat) + (2530878235 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((4119563149 : Nat) + (2530878235 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((4119563149 : Nat) + (2530878235 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((4119563149 : Nat) + (2530878235 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([45, 58, 2, 36, 54, 60, 29, 63, 15, 9, 24, 57, 17, 35] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 62, 47, 44, 62, 61, 61, 61, 47, 13, 61, 61, 61, 47, 62, 0, 50, 62, 62, 62, 62, 62, 62, 59, 56, 59, 59, 59, 47, 50, 0, 38, 50, 62, 27, 62, 14, 10, 18, 59, 18, 34, 44, 62, 38, 0, 38, 44, 61, 62, 47, 44, 56, 61, 53, 39, 62, 62, 50, 38, 0, 62, 62, 62, 62, 62, 62, 62, 53, 50, 61, 62, 62, 44, 62, 0, 61, 62, 62, 61, 56, 61, 61, 62, 61, 62, 27, 61, 62, 61, 0, 61, 13, 25, 25, 61, 25, 61, 61, 62, 62, 62, 62, 62, 61, 0, 47, 61, 62, 61, 61, 59, 47, 62, 14, 47, 62, 62, 13, 47, 0, 13, 27, 61, 27, 47, 13, 59, 10, 44, 62, 61, 25, 61, 13, 0, 25, 25, 25, 43, 61, 56, 18, 56, 62, 56, 25, 62, 27, 25, 0, 56, 25, 59, 61, 59, 59, 61, 62, 61, 61, 61, 61, 25, 56, 0, 25, 59, 61, 59, 18, 53, 53, 61, 25, 61, 27, 25, 25, 25, 0, 1, 47, 59, 34, 39, 50, 62, 61, 59, 47, 43, 59, 59, 1, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
