import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6360 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 17 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1769859351 : Nat) + (3116819324 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1769859351 : Nat) + (3116819324 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1769859351 : Nat) + (3116819324 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1769859351 : Nat) + (3116819324 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 18 (fun j i => Nat.testBit (([49, 1, 35, 11, 19, 59, 55, 2, 4, 37, 38, 41, 21, 22, 14, 13, 60, 8] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 33, 51, 57, 51, 57, 53, 51, 53, 53, 53, 57, 53, 53, 62, 57, 57, 57, 33, 0, 33, 9, 17, 57, 53, 3, 5, 33, 39, 33, 17, 23, 12, 9, 57, 9, 51, 33, 0, 43, 51, 51, 51, 3, 39, 39, 39, 43, 53, 51, 43, 43, 62, 43, 57, 9, 43, 0, 3, 43, 51, 10, 12, 43, 43, 43, 31, 31, 10, 9, 62, 10, 51, 17, 51, 3, 0, 51, 51, 3, 23, 53, 51, 57, 23, 23, 31, 31, 62, 26, 57, 57, 51, 43, 51, 0, 51, 58, 62, 57, 62, 57, 57, 62, 62, 57, 62, 58, 53, 53, 51, 51, 51, 51, 0, 51, 53, 53, 39, 57, 53, 23, 62, 53, 62, 62, 51, 3, 3, 10, 3, 58, 51, 0, 6, 39, 6, 43, 23, 6, 10, 12, 62, 10, 53, 5, 39, 12, 23, 62, 53, 6, 0, 5, 6, 44, 5, 6, 12, 12, 52, 12, 53, 33, 39, 43, 53, 57, 53, 39, 5, 0, 39, 33, 53, 53, 44, 5, 53, 44, 53, 39, 39, 43, 51, 62, 39, 6, 6, 39, 0, 44, 53, 6, 6, 44, 62, 44, 57, 33, 43, 43, 57, 57, 57, 43, 44, 33, 44, 0, 57, 62, 44, 9, 57, 9, 53, 17, 53, 31, 23, 57, 53, 23, 5, 53, 53, 57, 0, 23, 31, 5, 53, 28, 53, 23, 51, 31, 23, 62, 23, 6, 6, 53, 6, 62, 23, 0, 6, 31, 62, 28, 62, 12, 43, 10, 31, 62, 62, 10, 12, 44, 6, 44, 31, 6, 0, 12, 62, 12, 57, 9, 43, 9, 31, 57, 53, 12, 12, 5, 44, 9, 5, 31, 12, 0, 44, 12, 57, 57, 62, 62, 62, 62, 62, 62, 52, 53, 62, 57, 53, 62, 62, 44, 0, 44, 57, 9, 43, 10, 26, 58, 62, 10, 12, 44, 44, 9, 28, 28, 12, 12, 44, 0] : List Nat).getD (j.val * 18 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
