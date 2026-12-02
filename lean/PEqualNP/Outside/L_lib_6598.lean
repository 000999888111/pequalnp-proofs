import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6598 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((374849166 : Nat) + (2222783330 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((374849166 : Nat) + (2222783330 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((374849166 : Nat) + (2222783330 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((374849166 : Nat) + (2222783330 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([51, 63, 28, 53, 46, 40, 33, 25, 16, 54, 58, 2, 7, 43] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 59, 62, 55, 62, 59, 49, 59, 49, 55, 59, 35, 55, 59, 59, 0, 62, 61, 62, 62, 61, 61, 62, 62, 62, 62, 55, 59, 62, 62, 0, 61, 62, 60, 61, 29, 24, 62, 62, 30, 31, 62, 55, 61, 61, 0, 62, 61, 49, 61, 49, 55, 62, 55, 55, 61, 62, 62, 62, 62, 0, 42, 42, 62, 62, 62, 62, 42, 39, 42, 59, 62, 60, 61, 42, 0, 32, 57, 56, 62, 56, 42, 42, 42, 49, 61, 61, 49, 42, 32, 0, 57, 49, 55, 59, 35, 39, 35, 59, 61, 29, 61, 62, 57, 57, 0, 24, 62, 59, 27, 31, 59, 49, 62, 24, 49, 62, 56, 49, 24, 0, 48, 56, 0, 23, 59, 55, 62, 62, 55, 62, 62, 55, 62, 48, 0, 62, 34, 55, 62, 59, 62, 62, 62, 62, 56, 59, 59, 56, 62, 0, 42, 62, 59, 35, 62, 30, 55, 42, 42, 35, 27, 0, 34, 42, 0, 6, 42, 55, 55, 31, 55, 39, 42, 39, 31, 23, 55, 62, 6, 0, 39, 59, 59, 62, 61, 42, 42, 35, 59, 59, 62, 59, 42, 39, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
