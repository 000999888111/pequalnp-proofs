import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6810 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2398069717 : Nat) + (844680454 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2398069717 : Nat) + (844680454 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2398069717 : Nat) + (844680454 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2398069717 : Nat) + (844680454 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([33, 51, 13, 8, 4, 34, 16, 21, 26, 25, 31, 22, 52, 61, 43] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 35, 1, 1, 1, 32, 1, 1, 1, 1, 1, 1, 32, 37, 35, 35, 0, 1, 1, 1, 35, 48, 49, 50, 49, 55, 50, 48, 49, 35, 1, 1, 0, 12, 5, 1, 1, 5, 10, 29, 29, 5, 5, 29, 11, 1, 1, 12, 0, 12, 10, 24, 1, 10, 24, 10, 10, 12, 12, 10, 1, 1, 5, 12, 0, 32, 20, 5, 10, 1, 5, 20, 20, 5, 1, 32, 35, 1, 10, 32, 0, 32, 1, 10, 1, 3, 38, 32, 32, 35, 1, 48, 1, 24, 20, 32, 0, 20, 24, 24, 20, 20, 20, 20, 1, 1, 49, 5, 1, 5, 1, 20, 0, 20, 29, 29, 20, 20, 29, 1, 1, 50, 10, 10, 10, 10, 24, 20, 0, 24, 30, 30, 20, 24, 10, 1, 49, 29, 24, 1, 1, 24, 29, 24, 0, 29, 20, 20, 29, 11, 1, 55, 29, 10, 5, 3, 20, 29, 30, 29, 0, 30, 20, 29, 11, 1, 50, 5, 10, 20, 38, 20, 20, 30, 20, 30, 0, 20, 20, 3, 32, 48, 5, 12, 20, 32, 20, 20, 20, 20, 20, 20, 0, 53, 32, 37, 49, 29, 12, 5, 32, 20, 29, 24, 29, 29, 20, 53, 0, 41, 35, 35, 11, 10, 1, 35, 1, 1, 10, 11, 11, 3, 32, 41, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
