import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7122 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((713871487 : Nat) + (3852969930 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((713871487 : Nat) + (3852969930 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((713871487 : Nat) + (3852969930 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((713871487 : Nat) + (3852969930 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([15, 12, 38, 5, 23, 27, 29, 2, 35, 41, 42, 50, 49, 62] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 13, 46, 13, 31, 31, 31, 11, 43, 43, 46, 59, 59, 46, 13, 0, 46, 13, 31, 31, 28, 10, 46, 44, 46, 60, 60, 60, 46, 46, 0, 37, 54, 59, 60, 34, 34, 46, 46, 54, 54, 54, 13, 13, 37, 0, 21, 31, 21, 7, 37, 37, 46, 54, 37, 60, 31, 31, 54, 21, 0, 31, 31, 22, 51, 59, 59, 54, 51, 54, 31, 31, 59, 31, 31, 0, 31, 26, 59, 59, 59, 59, 59, 59, 31, 28, 60, 21, 31, 31, 0, 31, 59, 57, 60, 60, 57, 60, 11, 10, 34, 7, 22, 26, 31, 0, 34, 43, 34, 34, 51, 54, 43, 46, 34, 37, 51, 59, 59, 34, 0, 43, 43, 51, 51, 59, 43, 44, 46, 37, 59, 59, 57, 43, 43, 0, 43, 59, 57, 60, 46, 46, 46, 46, 59, 59, 60, 34, 43, 43, 0, 34, 59, 46, 59, 60, 54, 54, 54, 59, 60, 34, 51, 59, 34, 0, 51, 54, 59, 60, 54, 37, 51, 59, 57, 51, 51, 57, 59, 51, 0, 60, 46, 60, 54, 60, 54, 59, 60, 54, 59, 60, 46, 54, 60, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
