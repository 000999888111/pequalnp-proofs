import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6474 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3157820391 : Nat) + (3080682560 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3157820391 : Nat) + (3080682560 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3157820391 : Nat) + (3080682560 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3157820391 : Nat) + (3080682560 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([57, 52, 50, 31, 21, 44, 1, 7, 55, 38, 26, 19, 2, 42] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 53, 59, 59, 53, 41, 41, 59, 59, 62, 59, 59, 59, 59, 53, 0, 54, 62, 53, 36, 53, 54, 54, 54, 62, 54, 54, 62, 59, 54, 0, 62, 54, 62, 35, 54, 54, 54, 18, 18, 34, 34, 59, 62, 62, 0, 23, 62, 25, 23, 23, 62, 30, 23, 30, 62, 53, 53, 54, 23, 0, 53, 17, 23, 53, 54, 30, 23, 23, 62, 41, 36, 62, 62, 53, 0, 41, 47, 62, 36, 62, 62, 40, 40, 41, 53, 35, 25, 17, 41, 0, 3, 53, 39, 25, 17, 3, 41, 59, 54, 54, 23, 23, 47, 3, 0, 39, 39, 30, 23, 3, 47, 59, 54, 54, 23, 53, 62, 53, 39, 0, 54, 62, 23, 54, 62, 62, 54, 54, 62, 54, 36, 39, 39, 54, 0, 62, 54, 34, 34, 59, 62, 18, 30, 30, 62, 25, 30, 62, 62, 0, 18, 18, 10, 59, 54, 18, 23, 23, 62, 17, 23, 23, 54, 18, 0, 18, 59, 59, 54, 34, 30, 23, 40, 3, 3, 54, 34, 18, 18, 0, 34, 59, 62, 34, 62, 62, 40, 41, 47, 62, 34, 10, 59, 34, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
