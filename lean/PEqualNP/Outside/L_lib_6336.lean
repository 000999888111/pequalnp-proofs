import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6336 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((922200254 : Nat) + (2279172678 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((922200254 : Nat) + (2279172678 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((922200254 : Nat) + (2279172678 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((922200254 : Nat) + (2279172678 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([46, 34, 51, 63, 33, 43, 45, 58, 57, 3, 4, 28, 17, 48, 18, 54] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 42, 62, 62, 47, 47, 47, 62, 62, 47, 44, 62, 62, 62, 62, 62, 42, 0, 50, 62, 35, 42, 47, 50, 59, 35, 36, 62, 50, 50, 50, 50, 62, 50, 0, 59, 49, 59, 61, 59, 59, 35, 53, 62, 49, 50, 50, 50, 62, 62, 59, 0, 61, 59, 61, 62, 61, 59, 62, 62, 61, 62, 62, 62, 47, 35, 49, 61, 0, 35, 37, 59, 49, 35, 37, 61, 49, 49, 50, 53, 47, 42, 59, 59, 35, 0, 47, 59, 59, 35, 47, 62, 59, 59, 59, 62, 47, 47, 61, 61, 37, 47, 0, 62, 61, 47, 44, 61, 61, 61, 62, 62, 62, 50, 59, 62, 59, 59, 62, 0, 59, 59, 62, 62, 59, 50, 50, 62, 62, 59, 59, 61, 49, 59, 61, 59, 0, 59, 61, 61, 49, 49, 59, 62, 47, 35, 35, 59, 35, 35, 47, 59, 59, 0, 6, 31, 19, 50, 19, 50, 44, 36, 53, 62, 37, 47, 44, 62, 61, 6, 0, 12, 0, 36, 6, 36, 62, 62, 62, 62, 61, 62, 61, 62, 61, 31, 12, 0, 24, 60, 30, 62, 62, 50, 49, 61, 49, 59, 61, 59, 49, 19, 0, 24, 0, 49, 19, 53, 62, 50, 50, 62, 49, 59, 61, 50, 49, 50, 36, 60, 49, 0, 50, 50, 62, 50, 50, 62, 50, 59, 62, 50, 59, 19, 6, 30, 19, 50, 0, 50, 62, 50, 50, 62, 53, 62, 62, 62, 62, 50, 36, 62, 53, 50, 50, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
