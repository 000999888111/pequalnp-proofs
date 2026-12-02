import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6734 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 17 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3921096321 : Nat) + (3620918055 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3921096321 : Nat) + (3620918055 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3921096321 : Nat) + (3620918055 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3921096321 : Nat) + (3620918055 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 18 (fun j i => Nat.testBit (([7, 10, 18, 0, 34, 24, 27, 37, 9, 29, 17, 57, 30, 47, 44, 58, 52, 55] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 2, 2, 1, 2, 1, 3, 5, 1, 5, 1, 1, 6, 15, 4, 2, 4, 39, 2, 0, 2, 2, 2, 8, 26, 1, 8, 8, 1, 8, 14, 14, 8, 26, 2, 2, 2, 2, 0, 2, 2, 26, 19, 1, 1, 19, 19, 19, 22, 2, 2, 26, 22, 19, 1, 2, 2, 0, 2, 8, 1, 1, 1, 1, 1, 1, 2, 1, 4, 2, 4, 1, 2, 2, 2, 2, 0, 2, 2, 35, 1, 1, 1, 35, 2, 35, 36, 42, 36, 35, 1, 8, 26, 8, 2, 0, 25, 1, 8, 25, 25, 25, 26, 8, 8, 26, 28, 19, 3, 26, 19, 1, 2, 25, 0, 1, 25, 25, 19, 25, 26, 15, 8, 26, 19, 19, 5, 1, 1, 1, 35, 1, 1, 0, 1, 5, 1, 45, 4, 39, 36, 35, 36, 39, 1, 8, 1, 1, 1, 8, 25, 1, 0, 25, 1, 25, 8, 15, 8, 8, 1, 1, 5, 8, 19, 1, 1, 25, 25, 5, 25, 0, 25, 25, 28, 15, 12, 25, 28, 53, 1, 1, 19, 1, 1, 25, 19, 1, 1, 25, 0, 25, 19, 1, 1, 19, 48, 19, 1, 8, 19, 1, 35, 25, 25, 45, 25, 25, 25, 0, 25, 43, 45, 59, 48, 51, 6, 14, 22, 2, 2, 26, 26, 4, 8, 28, 19, 25, 0, 14, 12, 26, 22, 22, 15, 14, 2, 1, 35, 8, 15, 39, 15, 15, 1, 43, 14, 0, 45, 42, 36, 39, 4, 8, 2, 4, 36, 8, 8, 36, 8, 12, 1, 45, 12, 45, 0, 42, 36, 36, 2, 26, 26, 2, 42, 26, 26, 35, 8, 25, 19, 59, 26, 42, 42, 0, 48, 50, 4, 2, 22, 4, 36, 28, 19, 36, 1, 28, 48, 48, 22, 36, 36, 48, 0, 53, 39, 2, 19, 1, 35, 19, 19, 39, 1, 53, 19, 51, 22, 39, 36, 50, 53, 0] : List Nat).getD (j.val * 18 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
