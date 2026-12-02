import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6550 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2997530734 : Nat) + (3630429642 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2997530734 : Nat) + (3630429642 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2997530734 : Nat) + (3630429642 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2997530734 : Nat) + (3630429642 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([48, 59, 2, 53, 25, 5, 19, 33, 31, 39, 54, 40, 45, 28] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 58, 50, 52, 57, 52, 51, 32, 61, 55, 52, 56, 61, 56, 58, 0, 58, 61, 57, 61, 51, 57, 27, 55, 58, 58, 61, 61, 50, 58, 0, 55, 27, 7, 18, 34, 30, 34, 50, 34, 43, 30, 52, 61, 55, 0, 61, 37, 55, 37, 61, 55, 55, 61, 61, 61, 57, 57, 27, 61, 0, 9, 27, 57, 27, 61, 61, 57, 61, 24, 52, 61, 7, 37, 9, 0, 7, 37, 7, 37, 55, 41, 37, 20, 51, 51, 18, 55, 27, 7, 0, 51, 27, 55, 55, 58, 61, 30, 32, 57, 34, 37, 57, 37, 51, 0, 61, 37, 55, 41, 41, 61, 61, 27, 30, 61, 27, 7, 27, 61, 0, 55, 55, 61, 61, 30, 55, 55, 34, 55, 61, 37, 55, 37, 55, 0, 55, 43, 37, 61, 52, 58, 50, 55, 61, 55, 55, 55, 55, 55, 0, 58, 61, 52, 56, 58, 34, 61, 57, 41, 58, 41, 61, 43, 58, 0, 41, 56, 61, 61, 43, 61, 61, 37, 61, 41, 61, 37, 61, 41, 0, 61, 56, 61, 30, 61, 24, 20, 30, 61, 30, 61, 52, 56, 61, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
