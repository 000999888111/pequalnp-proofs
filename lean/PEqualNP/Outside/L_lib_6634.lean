import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6634 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3275429599 : Nat) + (3013032888 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3275429599 : Nat) + (3013032888 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3275429599 : Nat) + (3013032888 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3275429599 : Nat) + (3013032888 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([10, 30, 50, 43, 55, 7, 19, 9, 21, 0, 12, 37, 49, 52, 40] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 26, 58, 42, 62, 15, 27, 11, 29, 8, 14, 47, 59, 62, 42, 26, 0, 62, 62, 62, 23, 27, 29, 29, 28, 28, 62, 62, 62, 62, 58, 62, 0, 59, 54, 54, 51, 59, 54, 34, 62, 54, 51, 54, 58, 42, 62, 59, 0, 59, 47, 59, 11, 59, 42, 47, 47, 59, 62, 42, 62, 62, 54, 59, 0, 23, 51, 59, 53, 54, 62, 53, 53, 54, 62, 15, 23, 54, 47, 23, 0, 23, 15, 23, 5, 15, 5, 53, 54, 47, 27, 27, 51, 59, 51, 23, 0, 27, 23, 18, 29, 53, 51, 54, 59, 11, 29, 59, 11, 59, 15, 27, 0, 29, 8, 13, 33, 33, 53, 8, 29, 29, 54, 59, 53, 23, 23, 29, 0, 5, 29, 53, 53, 53, 53, 8, 28, 34, 42, 54, 5, 18, 8, 5, 0, 8, 33, 33, 32, 32, 14, 28, 62, 47, 62, 15, 29, 13, 29, 8, 0, 13, 53, 28, 8, 47, 62, 54, 47, 53, 5, 53, 33, 53, 33, 13, 0, 53, 53, 33, 59, 62, 51, 59, 53, 53, 51, 33, 53, 33, 53, 53, 0, 53, 33, 62, 62, 54, 62, 54, 54, 54, 53, 53, 32, 28, 53, 53, 0, 32, 42, 62, 58, 42, 62, 47, 59, 8, 53, 32, 8, 33, 33, 32, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
