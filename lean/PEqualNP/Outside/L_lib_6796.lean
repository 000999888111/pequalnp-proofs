import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6796 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4181682067 : Nat) + (180789822 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((4181682067 : Nat) + (180789822 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((4181682067 : Nat) + (180789822 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((4181682067 : Nat) + (180789822 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([7, 47, 55, 10, 34, 37, 13, 30, 27, 57, 18, 1, 4, 21, 24] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 15, 23, 2, 2, 5, 5, 6, 3, 3, 2, 3, 5, 5, 2, 15, 0, 39, 11, 38, 39, 15, 15, 11, 43, 2, 3, 5, 5, 11, 23, 39, 0, 2, 38, 39, 5, 22, 23, 51, 22, 3, 5, 23, 22, 2, 11, 2, 0, 2, 2, 11, 26, 11, 11, 2, 2, 2, 2, 26, 2, 38, 38, 2, 0, 32, 2, 2, 2, 32, 2, 2, 2, 2, 2, 5, 39, 39, 2, 32, 0, 5, 5, 3, 53, 2, 5, 5, 5, 5, 5, 15, 5, 11, 2, 5, 0, 12, 11, 25, 2, 5, 5, 5, 12, 6, 15, 22, 26, 2, 5, 12, 0, 26, 25, 22, 2, 6, 22, 26, 3, 11, 23, 11, 2, 3, 11, 26, 0, 25, 26, 3, 2, 23, 25, 3, 43, 51, 11, 32, 53, 25, 25, 25, 0, 25, 25, 5, 25, 25, 2, 2, 22, 2, 2, 2, 2, 22, 26, 25, 0, 2, 2, 22, 26, 3, 3, 3, 2, 2, 5, 5, 2, 3, 25, 2, 0, 5, 5, 25, 5, 5, 5, 2, 2, 5, 5, 6, 2, 5, 2, 5, 0, 5, 12, 5, 5, 23, 2, 2, 5, 5, 22, 23, 25, 22, 5, 5, 0, 25, 2, 11, 22, 26, 2, 5, 12, 26, 25, 25, 26, 25, 12, 25, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
