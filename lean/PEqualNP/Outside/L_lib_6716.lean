import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6716 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2122792363 : Nat) + (4184580805 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2122792363 : Nat) + (4184580805 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2122792363 : Nat) + (4184580805 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2122792363 : Nat) + (4184580805 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([23, 41, 18, 34, 39, 54, 30, 56, 51, 53, 63, 0, 3, 10, 25, 12] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 57, 22, 55, 55, 55, 31, 58, 55, 55, 55, 22, 19, 31, 31, 31, 57, 0, 58, 43, 43, 58, 58, 57, 57, 57, 57, 40, 43, 43, 57, 44, 22, 58, 0, 50, 55, 50, 22, 58, 50, 55, 58, 2, 19, 2, 24, 24, 55, 43, 50, 0, 35, 50, 58, 58, 50, 55, 58, 2, 35, 42, 58, 46, 55, 43, 55, 35, 0, 55, 55, 58, 55, 55, 55, 37, 35, 46, 57, 46, 55, 58, 50, 50, 55, 0, 22, 58, 55, 55, 55, 52, 55, 58, 58, 52, 31, 58, 22, 58, 55, 22, 0, 58, 58, 55, 31, 24, 31, 14, 31, 14, 58, 57, 58, 58, 58, 58, 58, 0, 58, 57, 58, 40, 58, 58, 57, 44, 55, 57, 50, 50, 55, 55, 58, 58, 0, 55, 55, 50, 35, 58, 57, 58, 55, 57, 55, 55, 55, 55, 55, 57, 55, 0, 55, 52, 55, 58, 57, 52, 55, 57, 58, 58, 55, 55, 31, 58, 55, 55, 0, 58, 55, 58, 57, 46, 22, 40, 2, 2, 37, 52, 24, 40, 50, 52, 58, 0, 2, 2, 24, 4, 19, 43, 19, 35, 35, 55, 31, 58, 35, 55, 55, 2, 0, 2, 19, 15, 31, 43, 2, 42, 46, 58, 14, 58, 58, 58, 58, 2, 2, 0, 24, 14, 31, 57, 24, 58, 57, 58, 31, 57, 57, 57, 57, 24, 19, 24, 0, 24, 31, 44, 24, 46, 46, 52, 14, 44, 58, 52, 46, 4, 15, 14, 24, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
