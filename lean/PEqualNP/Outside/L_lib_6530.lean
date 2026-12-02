import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6530 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3401832189 : Nat) + (3463850069 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3401832189 : Nat) + (3463850069 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3401832189 : Nat) + (3463850069 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3401832189 : Nat) + (3463850069 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([45, 9, 43, 16, 49, 27, 3, 5, 10, 12, 32, 52, 50, 22] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 41, 47, 61, 61, 61, 47, 37, 47, 44, 44, 61, 61, 61, 41, 0, 41, 24, 41, 11, 11, 13, 11, 13, 41, 61, 56, 29, 47, 41, 0, 56, 51, 11, 35, 47, 42, 47, 42, 61, 51, 55, 61, 24, 56, 0, 48, 26, 19, 21, 26, 28, 48, 48, 48, 20, 61, 41, 51, 48, 0, 51, 51, 37, 56, 61, 48, 48, 51, 55, 61, 11, 11, 26, 51, 0, 19, 29, 26, 29, 56, 61, 51, 26, 47, 11, 35, 19, 51, 19, 0, 1, 11, 13, 35, 55, 51, 19, 37, 13, 47, 21, 37, 29, 1, 0, 13, 13, 37, 37, 55, 21, 47, 11, 42, 26, 56, 26, 11, 13, 0, 8, 42, 60, 42, 26, 44, 13, 47, 28, 61, 29, 13, 13, 8, 0, 44, 60, 60, 28, 44, 41, 42, 48, 48, 56, 35, 37, 42, 44, 0, 48, 48, 48, 61, 61, 61, 48, 48, 61, 55, 37, 60, 60, 48, 0, 48, 20, 61, 56, 51, 48, 51, 51, 51, 55, 42, 60, 48, 48, 0, 18, 61, 29, 55, 20, 55, 26, 19, 21, 26, 28, 48, 20, 18, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
