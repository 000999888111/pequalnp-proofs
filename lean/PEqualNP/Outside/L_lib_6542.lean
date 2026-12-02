import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6542 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3611847911 : Nat) + (159275130 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3611847911 : Nat) + (159275130 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3611847911 : Nat) + (159275130 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3611847911 : Nat) + (159275130 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([13, 7, 19, 25, 56, 31, 28, 50, 11, 2, 22, 59, 1, 49, 52, 44] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 15, 29, 29, 61, 29, 29, 63, 15, 15, 29, 63, 9, 61, 61, 45, 15, 0, 23, 29, 63, 23, 29, 55, 15, 3, 23, 63, 3, 55, 55, 47, 29, 23, 0, 27, 58, 27, 29, 18, 27, 18, 23, 27, 17, 17, 55, 63, 29, 29, 27, 0, 57, 29, 29, 58, 27, 27, 29, 57, 17, 57, 61, 61, 61, 63, 58, 57, 0, 63, 60, 58, 58, 58, 62, 58, 57, 57, 60, 60, 29, 23, 27, 29, 63, 0, 29, 63, 27, 27, 23, 63, 29, 63, 63, 63, 29, 29, 29, 29, 60, 29, 0, 62, 29, 20, 20, 63, 29, 61, 60, 60, 63, 55, 18, 58, 58, 63, 62, 0, 58, 34, 18, 58, 48, 48, 48, 62, 15, 15, 27, 27, 58, 27, 29, 58, 0, 3, 27, 27, 9, 57, 63, 47, 15, 3, 18, 27, 58, 27, 20, 34, 3, 0, 18, 58, 3, 48, 48, 42, 29, 23, 23, 29, 62, 23, 20, 18, 27, 18, 0, 63, 23, 55, 20, 62, 63, 63, 27, 57, 58, 63, 63, 58, 27, 58, 63, 0, 57, 57, 63, 63, 9, 3, 17, 17, 57, 29, 29, 48, 9, 3, 23, 57, 0, 17, 48, 45, 61, 55, 17, 57, 57, 63, 61, 48, 57, 48, 55, 57, 17, 0, 48, 61, 61, 55, 55, 61, 60, 63, 60, 48, 63, 48, 20, 63, 48, 48, 0, 60, 45, 47, 63, 61, 60, 63, 60, 62, 47, 42, 62, 63, 45, 61, 60, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
