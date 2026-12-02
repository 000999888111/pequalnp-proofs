import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6662 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((202616669 : Nat) + (2007865407 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((202616669 : Nat) + (2007865407 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((202616669 : Nat) + (2007865407 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((202616669 : Nat) + (2007865407 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([17, 20, 6, 44, 57, 53, 62, 33, 48, 51, 3, 8, 13, 47, 26] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 21, 23, 52, 49, 49, 63, 49, 49, 49, 19, 25, 29, 63, 25, 21, 0, 22, 52, 52, 52, 54, 52, 52, 54, 23, 28, 29, 63, 30, 23, 22, 0, 46, 63, 54, 54, 39, 54, 54, 7, 14, 14, 46, 30, 52, 52, 46, 0, 45, 52, 46, 45, 52, 63, 46, 40, 45, 46, 46, 49, 52, 63, 45, 0, 49, 63, 49, 49, 59, 59, 41, 45, 63, 59, 49, 52, 54, 52, 49, 0, 63, 49, 52, 49, 49, 52, 45, 63, 63, 63, 54, 54, 46, 63, 63, 0, 63, 54, 63, 63, 46, 63, 63, 30, 49, 52, 39, 45, 49, 49, 63, 0, 49, 49, 1, 41, 45, 45, 59, 49, 52, 54, 52, 49, 52, 54, 49, 0, 49, 49, 40, 52, 63, 24, 49, 54, 54, 63, 59, 49, 63, 49, 49, 0, 19, 59, 63, 63, 59, 19, 23, 7, 46, 59, 49, 63, 1, 49, 19, 0, 1, 7, 39, 19, 25, 28, 14, 40, 41, 52, 46, 41, 40, 59, 1, 0, 12, 46, 24, 29, 29, 14, 45, 45, 45, 63, 45, 52, 63, 7, 12, 0, 45, 31, 63, 63, 46, 46, 63, 63, 63, 45, 63, 63, 39, 46, 45, 0, 63, 25, 30, 30, 46, 59, 63, 30, 59, 24, 59, 19, 24, 31, 63, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
