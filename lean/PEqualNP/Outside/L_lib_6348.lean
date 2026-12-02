import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6348 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3102451296 : Nat) + (1453848388 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3102451296 : Nat) + (1453848388 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3102451296 : Nat) + (1453848388 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3102451296 : Nat) + (1453848388 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([10, 22, 27, 28, 5, 55, 38, 9, 40, 47, 57, 62, 50, 16] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 30, 26, 30, 14, 63, 14, 11, 8, 43, 59, 30, 26, 26, 30, 0, 30, 30, 20, 54, 54, 30, 56, 63, 63, 54, 54, 20, 26, 30, 0, 30, 25, 63, 63, 25, 59, 63, 59, 63, 59, 26, 30, 30, 30, 0, 20, 63, 54, 25, 56, 63, 61, 30, 56, 24, 14, 20, 25, 20, 0, 39, 39, 1, 37, 39, 61, 63, 54, 20, 63, 54, 63, 63, 39, 0, 54, 63, 63, 63, 63, 63, 54, 54, 14, 54, 63, 54, 39, 54, 0, 43, 36, 39, 63, 54, 54, 54, 11, 30, 25, 25, 1, 63, 43, 0, 8, 43, 25, 63, 59, 25, 8, 56, 59, 56, 37, 63, 36, 8, 0, 43, 56, 56, 56, 56, 43, 63, 63, 63, 39, 63, 39, 43, 43, 0, 63, 63, 63, 63, 59, 63, 59, 61, 61, 63, 63, 25, 56, 63, 0, 63, 59, 56, 30, 54, 63, 30, 63, 63, 54, 63, 56, 63, 63, 0, 54, 56, 26, 54, 59, 56, 54, 54, 54, 59, 56, 63, 59, 54, 0, 18, 26, 20, 26, 24, 20, 54, 54, 25, 56, 63, 56, 56, 18, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
