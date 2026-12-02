import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7160 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1094532999 : Nat) + (4152531987 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1094532999 : Nat) + (4152531987 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1094532999 : Nat) + (4152531987 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1094532999 : Nat) + (4152531987 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([7, 19, 21, 30, 55, 47, 36, 49, 61, 58, 1, 11, 2, 24, 12] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 3, 5, 6, 23, 15, 4, 3, 5, 3, 3, 3, 3, 3, 4, 3, 0, 17, 22, 23, 3, 3, 17, 17, 26, 3, 3, 3, 17, 3, 5, 17, 0, 22, 23, 5, 4, 17, 29, 17, 5, 3, 3, 17, 4, 6, 22, 22, 0, 22, 14, 4, 17, 28, 26, 3, 14, 6, 26, 14, 23, 23, 23, 22, 0, 39, 37, 51, 53, 50, 3, 3, 3, 17, 4, 15, 3, 5, 14, 39, 0, 37, 35, 45, 46, 3, 15, 3, 14, 14, 4, 3, 4, 4, 37, 37, 0, 37, 37, 34, 4, 3, 4, 4, 4, 3, 17, 17, 17, 51, 35, 37, 0, 53, 48, 17, 3, 3, 17, 4, 5, 17, 29, 28, 53, 45, 37, 53, 0, 59, 5, 15, 3, 25, 28, 3, 26, 17, 26, 50, 46, 34, 48, 59, 0, 3, 26, 26, 26, 14, 3, 3, 5, 3, 3, 3, 4, 17, 5, 3, 0, 3, 3, 17, 4, 3, 3, 3, 14, 3, 15, 3, 3, 15, 26, 3, 0, 3, 25, 14, 3, 3, 3, 6, 3, 3, 4, 3, 3, 26, 3, 3, 0, 26, 4, 3, 17, 17, 26, 17, 14, 4, 17, 25, 26, 17, 25, 26, 0, 28, 4, 3, 4, 14, 4, 14, 4, 4, 28, 14, 4, 14, 4, 28, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
