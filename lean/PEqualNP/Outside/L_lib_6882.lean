import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6882 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3649527926 : Nat) + (344705777 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3649527926 : Nat) + (344705777 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3649527926 : Nat) + (344705777 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3649527926 : Nat) + (344705777 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([58, 13, 27, 41, 60, 1, 18, 23, 24, 32, 51, 30, 47, 37, 6] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 8, 26, 40, 56, 0, 26, 19, 26, 34, 50, 26, 42, 33, 10, 8, 0, 9, 9, 12, 9, 0, 7, 8, 0, 3, 12, 15, 45, 7, 26, 9, 0, 9, 25, 3, 19, 19, 25, 0, 19, 26, 11, 3, 3, 40, 9, 9, 0, 40, 9, 0, 3, 8, 33, 33, 8, 45, 33, 0, 56, 12, 25, 40, 0, 0, 20, 20, 56, 40, 50, 62, 44, 44, 12, 0, 9, 3, 9, 0, 0, 0, 3, 0, 0, 3, 0, 3, 33, 0, 26, 0, 19, 0, 20, 0, 0, 19, 26, 0, 19, 22, 3, 0, 22, 19, 7, 19, 3, 20, 3, 19, 0, 19, 0, 19, 22, 7, 7, 7, 26, 8, 25, 8, 56, 0, 26, 19, 0, 0, 19, 26, 8, 0, 0, 34, 0, 0, 33, 40, 0, 0, 0, 0, 0, 33, 0, 33, 33, 0, 50, 3, 19, 33, 50, 3, 19, 19, 19, 33, 0, 19, 35, 33, 3, 26, 12, 26, 8, 62, 0, 22, 22, 26, 0, 19, 0, 15, 7, 22, 42, 15, 11, 45, 44, 3, 3, 7, 8, 33, 35, 15, 0, 45, 7, 33, 45, 3, 33, 44, 33, 0, 7, 0, 33, 33, 7, 45, 0, 7, 10, 7, 3, 0, 12, 0, 22, 7, 0, 0, 3, 22, 7, 7, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
