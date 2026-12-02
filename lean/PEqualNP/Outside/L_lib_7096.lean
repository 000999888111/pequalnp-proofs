import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7096 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2261917327 : Nat) + (2653926414 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2261917327 : Nat) + (2653926414 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2261917327 : Nat) + (2653926414 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2261917327 : Nat) + (2653926414 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([12, 60, 20, 45, 53, 7, 31, 0, 11, 26, 48, 34, 33, 59, 25] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 28, 28, 13, 61, 15, 30, 8, 15, 30, 56, 46, 41, 62, 29, 28, 0, 52, 61, 61, 62, 62, 56, 62, 62, 56, 62, 61, 62, 61, 28, 52, 0, 61, 52, 21, 30, 16, 30, 30, 52, 54, 52, 62, 29, 13, 61, 61, 0, 61, 39, 61, 41, 43, 62, 61, 46, 41, 61, 61, 61, 61, 52, 61, 0, 55, 61, 52, 61, 62, 52, 55, 37, 61, 61, 15, 62, 21, 39, 55, 0, 15, 6, 15, 30, 55, 39, 39, 55, 29, 30, 62, 30, 61, 61, 15, 0, 30, 27, 30, 62, 62, 61, 27, 29, 8, 56, 16, 41, 52, 6, 30, 0, 8, 24, 32, 32, 32, 56, 24, 15, 62, 30, 43, 61, 15, 27, 8, 0, 27, 56, 43, 43, 43, 27, 30, 62, 30, 62, 62, 30, 30, 24, 27, 0, 56, 18, 56, 27, 27, 56, 56, 52, 61, 52, 55, 62, 32, 56, 56, 0, 32, 32, 56, 56, 46, 62, 54, 46, 55, 39, 62, 32, 43, 18, 32, 0, 32, 43, 56, 41, 61, 52, 41, 37, 39, 61, 32, 43, 56, 32, 32, 0, 43, 41, 62, 62, 62, 61, 61, 55, 27, 56, 43, 27, 56, 43, 43, 0, 27, 29, 61, 29, 61, 61, 29, 29, 24, 27, 27, 56, 56, 41, 27, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
