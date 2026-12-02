import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6552 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3110852123 : Nat) + (2016255395 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3110852123 : Nat) + (2016255395 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3110852123 : Nat) + (2016255395 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3110852123 : Nat) + (2016255395 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([22, 9, 62, 3, 4, 10, 15, 39, 33, 40, 43, 27, 50, 16, 28, 53] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 30, 54, 23, 20, 30, 30, 55, 55, 58, 63, 30, 54, 20, 30, 55, 30, 0, 63, 11, 13, 11, 13, 45, 41, 41, 41, 25, 58, 25, 25, 57, 54, 63, 0, 63, 54, 58, 63, 63, 63, 58, 63, 63, 58, 58, 30, 63, 23, 11, 63, 0, 7, 11, 11, 35, 35, 41, 35, 11, 35, 18, 30, 55, 20, 13, 54, 7, 0, 8, 13, 38, 36, 36, 46, 30, 54, 20, 20, 52, 30, 11, 58, 11, 8, 0, 11, 46, 41, 8, 11, 26, 58, 26, 30, 63, 30, 13, 63, 11, 13, 11, 0, 7, 45, 46, 11, 11, 63, 30, 30, 63, 55, 45, 63, 35, 38, 46, 7, 0, 35, 46, 35, 63, 55, 55, 63, 55, 55, 41, 63, 35, 36, 41, 45, 35, 0, 41, 41, 57, 49, 49, 57, 49, 58, 41, 58, 41, 36, 8, 46, 46, 41, 0, 41, 58, 58, 56, 56, 57, 63, 41, 63, 35, 46, 11, 11, 35, 41, 41, 0, 11, 58, 58, 63, 63, 30, 25, 63, 11, 30, 26, 11, 63, 57, 58, 11, 0, 58, 26, 30, 63, 54, 58, 58, 35, 54, 58, 63, 55, 49, 58, 58, 58, 0, 18, 58, 55, 20, 25, 58, 18, 20, 26, 30, 55, 49, 56, 58, 26, 18, 0, 20, 52, 30, 25, 30, 30, 20, 30, 30, 63, 57, 56, 63, 30, 58, 20, 0, 52, 55, 57, 63, 55, 52, 63, 63, 55, 49, 57, 63, 63, 55, 52, 52, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
