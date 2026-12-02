import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7200 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3391992029 : Nat) + (2870301037 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3391992029 : Nat) + (2870301037 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3391992029 : Nat) + (2870301037 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3391992029 : Nat) + (2870301037 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([21, 37, 30, 52, 13, 44, 56, 25, 61, 4, 38, 35, 7, 19, 16] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 53, 29, 53, 29, 60, 60, 29, 53, 20, 55, 55, 23, 23, 20, 53, 0, 62, 53, 45, 45, 60, 53, 53, 36, 39, 39, 39, 55, 53, 29, 62, 0, 62, 29, 62, 62, 29, 62, 28, 62, 62, 23, 26, 28, 53, 53, 62, 0, 60, 60, 60, 60, 60, 36, 54, 55, 55, 55, 20, 29, 45, 29, 60, 0, 45, 60, 29, 45, 5, 47, 47, 5, 29, 29, 60, 45, 62, 60, 45, 0, 60, 60, 60, 36, 36, 47, 47, 62, 60, 60, 60, 62, 60, 60, 60, 0, 24, 60, 60, 62, 58, 62, 58, 24, 29, 53, 29, 60, 29, 60, 24, 0, 29, 29, 62, 51, 29, 17, 24, 53, 53, 62, 60, 45, 60, 60, 29, 0, 60, 62, 55, 55, 55, 60, 20, 36, 28, 36, 5, 36, 60, 29, 60, 0, 36, 39, 5, 23, 20, 55, 39, 62, 54, 47, 36, 62, 62, 62, 36, 0, 39, 39, 55, 54, 55, 39, 62, 55, 47, 47, 58, 51, 55, 39, 39, 0, 39, 51, 51, 23, 39, 23, 55, 5, 47, 62, 29, 55, 5, 39, 39, 0, 23, 23, 23, 55, 26, 55, 29, 62, 58, 17, 55, 23, 55, 51, 23, 0, 17, 20, 53, 28, 20, 29, 60, 24, 24, 60, 20, 54, 51, 23, 17, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
