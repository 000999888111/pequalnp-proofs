import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7230 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4032637318 : Nat) + (1786128663 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((4032637318 : Nat) + (1786128663 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((4032637318 : Nat) + (1786128663 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((4032637318 : Nat) + (1786128663 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([7, 1, 8, 11, 19, 59, 2, 32, 16, 49, 52, 62, 45, 28] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 5, 15, 15, 23, 63, 6, 39, 23, 55, 55, 63, 47, 23, 5, 0, 9, 9, 17, 51, 3, 0, 17, 17, 48, 63, 41, 25, 15, 9, 0, 10, 27, 58, 10, 0, 24, 56, 60, 60, 44, 24, 15, 9, 10, 0, 27, 27, 10, 42, 27, 51, 63, 63, 47, 27, 23, 17, 27, 27, 0, 51, 3, 51, 17, 51, 55, 63, 63, 27, 63, 51, 58, 27, 51, 0, 58, 58, 58, 51, 63, 63, 63, 63, 6, 3, 10, 10, 3, 58, 0, 0, 0, 51, 48, 58, 47, 26, 39, 0, 0, 42, 51, 58, 0, 0, 48, 48, 48, 60, 44, 60, 23, 17, 24, 27, 17, 58, 0, 48, 0, 48, 48, 60, 60, 24, 55, 17, 56, 51, 51, 51, 51, 48, 48, 0, 48, 63, 41, 60, 55, 48, 60, 63, 55, 63, 48, 48, 48, 48, 0, 60, 60, 60, 63, 63, 60, 63, 63, 63, 58, 60, 60, 63, 60, 0, 63, 60, 47, 41, 44, 47, 63, 63, 47, 44, 60, 41, 60, 63, 0, 60, 23, 25, 24, 27, 27, 63, 26, 60, 24, 60, 60, 60, 60, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
