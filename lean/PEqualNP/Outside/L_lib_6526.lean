import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6526 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3251970354 : Nat) + (4063063008 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3251970354 : Nat) + (4063063008 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3251970354 : Nat) + (4063063008 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3251970354 : Nat) + (4063063008 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([1, 4, 43, 40, 24, 51, 48, 39, 13, 46, 53, 57, 60, 30] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 0, 35, 33, 25, 49, 49, 35, 9, 47, 49, 49, 56, 29, 0, 0, 47, 44, 28, 55, 52, 36, 12, 44, 52, 56, 52, 28, 35, 47, 0, 42, 59, 59, 59, 47, 47, 47, 59, 59, 59, 59, 33, 44, 42, 0, 56, 59, 56, 47, 44, 44, 56, 56, 56, 58, 25, 28, 59, 56, 0, 59, 56, 59, 29, 58, 56, 56, 56, 28, 49, 55, 59, 59, 59, 0, 49, 55, 59, 59, 55, 59, 59, 59, 49, 52, 59, 56, 56, 49, 0, 55, 56, 58, 52, 56, 56, 58, 35, 36, 47, 47, 59, 55, 55, 0, 47, 47, 55, 59, 55, 55, 9, 12, 47, 44, 29, 59, 56, 47, 0, 47, 29, 29, 44, 29, 47, 44, 47, 44, 58, 59, 58, 47, 47, 0, 55, 59, 44, 14, 49, 52, 59, 56, 56, 55, 52, 55, 29, 55, 0, 49, 52, 55, 49, 56, 59, 56, 56, 59, 56, 59, 29, 59, 49, 0, 56, 59, 56, 52, 59, 56, 56, 59, 56, 55, 44, 44, 52, 56, 0, 28, 29, 28, 59, 58, 28, 59, 58, 55, 29, 14, 55, 59, 28, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
