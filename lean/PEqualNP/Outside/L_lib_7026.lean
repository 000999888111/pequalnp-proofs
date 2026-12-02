import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7026 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2174551930 : Nat) + (2573008123 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2174551930 : Nat) + (2573008123 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2174551930 : Nat) + (2573008123 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2174551930 : Nat) + (2573008123 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([9, 10, 23, 24, 18, 3, 32, 5, 6, 20, 54, 60, 45, 59] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 11, 29, 25, 27, 11, 41, 13, 15, 29, 62, 61, 41, 57, 11, 0, 30, 26, 26, 11, 40, 15, 14, 30, 62, 62, 41, 58, 29, 30, 0, 30, 22, 7, 55, 21, 22, 22, 55, 62, 61, 55, 25, 26, 30, 0, 26, 27, 48, 29, 30, 28, 62, 28, 61, 58, 27, 26, 22, 26, 0, 2, 48, 22, 22, 22, 22, 62, 62, 58, 11, 11, 7, 27, 2, 0, 34, 7, 7, 22, 55, 62, 41, 27, 41, 40, 55, 48, 48, 34, 0, 0, 34, 48, 48, 48, 41, 58, 13, 15, 21, 29, 22, 7, 0, 0, 7, 21, 55, 61, 13, 61, 15, 14, 22, 30, 22, 7, 34, 7, 0, 22, 22, 62, 15, 62, 29, 30, 22, 28, 22, 22, 48, 21, 22, 0, 22, 28, 61, 62, 62, 62, 55, 62, 22, 55, 48, 55, 22, 22, 0, 62, 62, 62, 61, 62, 62, 28, 62, 62, 48, 61, 62, 28, 62, 0, 61, 62, 41, 41, 61, 61, 62, 41, 41, 13, 15, 61, 62, 61, 0, 61, 57, 58, 55, 58, 58, 27, 58, 61, 62, 62, 62, 62, 61, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
