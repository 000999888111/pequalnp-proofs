import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6606 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1898254515 : Nat) + (2808713051 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1898254515 : Nat) + (2808713051 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1898254515 : Nat) + (2808713051 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1898254515 : Nat) + (2808713051 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([7, 18, 30, 12, 51, 54, 24, 36, 1, 63, 21, 57, 43, 58] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 2, 6, 6, 3, 6, 2, 6, 3, 15, 23, 3, 3, 2, 2, 0, 22, 2, 19, 22, 26, 2, 2, 19, 17, 17, 2, 26, 6, 22, 0, 14, 19, 22, 26, 6, 2, 31, 20, 25, 10, 26, 6, 2, 14, 0, 2, 6, 8, 44, 8, 13, 13, 8, 8, 8, 3, 19, 19, 2, 0, 50, 17, 34, 3, 55, 17, 49, 59, 50, 6, 22, 22, 6, 50, 0, 20, 52, 2, 55, 20, 49, 34, 50, 2, 26, 26, 8, 17, 20, 0, 8, 8, 25, 17, 25, 8, 26, 6, 2, 6, 44, 34, 52, 8, 0, 37, 37, 20, 37, 34, 34, 3, 2, 2, 8, 3, 2, 8, 37, 0, 3, 17, 9, 3, 2, 15, 19, 31, 13, 55, 55, 25, 37, 3, 0, 23, 59, 59, 59, 23, 17, 20, 13, 17, 20, 17, 20, 17, 23, 0, 17, 3, 17, 3, 17, 25, 8, 49, 49, 25, 37, 9, 59, 17, 0, 59, 59, 3, 2, 10, 8, 59, 34, 8, 34, 3, 59, 3, 59, 0, 59, 2, 26, 26, 8, 50, 50, 26, 34, 2, 59, 17, 59, 59, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
