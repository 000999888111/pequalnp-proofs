import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7264 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3642018234 : Nat) + (846015651 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3642018234 : Nat) + (846015651 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3642018234 : Nat) + (846015651 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3642018234 : Nat) + (846015651 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([8, 18, 51, 54, 42, 48, 57, 60, 20, 45, 33, 39, 3, 27, 14] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 26, 59, 62, 40, 56, 56, 56, 16, 44, 41, 47, 10, 26, 12, 26, 0, 19, 22, 58, 16, 59, 62, 22, 63, 49, 55, 19, 26, 26, 59, 19, 0, 55, 59, 49, 59, 63, 55, 63, 49, 55, 35, 59, 63, 62, 22, 55, 0, 62, 52, 63, 62, 52, 63, 55, 55, 55, 63, 62, 40, 58, 59, 62, 0, 58, 59, 62, 62, 47, 41, 47, 35, 59, 46, 56, 16, 49, 52, 58, 0, 56, 56, 52, 56, 49, 55, 49, 59, 62, 56, 59, 59, 63, 59, 56, 0, 56, 56, 41, 49, 63, 59, 59, 63, 56, 62, 63, 62, 62, 56, 56, 0, 52, 44, 56, 63, 63, 63, 62, 16, 22, 55, 52, 62, 52, 56, 52, 0, 52, 52, 55, 23, 29, 22, 44, 63, 63, 63, 47, 56, 41, 44, 52, 0, 41, 47, 47, 63, 47, 41, 49, 49, 55, 41, 49, 49, 56, 52, 41, 0, 35, 35, 59, 47, 47, 55, 55, 55, 47, 55, 63, 63, 55, 47, 35, 0, 35, 63, 47, 10, 19, 35, 55, 35, 49, 59, 63, 23, 47, 35, 35, 0, 19, 10, 26, 26, 59, 63, 59, 59, 59, 63, 29, 63, 59, 63, 19, 0, 26, 12, 26, 63, 62, 46, 62, 63, 62, 22, 47, 47, 47, 10, 26, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
