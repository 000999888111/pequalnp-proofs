import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6748 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((620453261 : Nat) + (3801586149 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((620453261 : Nat) + (3801586149 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((620453261 : Nat) + (3801586149 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((620453261 : Nat) + (3801586149 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([26, 37, 38, 62, 14, 44, 29, 57, 43, 50, 0, 52, 22, 17, 3, 55] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 60, 58, 58, 30, 60, 31, 59, 59, 58, 24, 60, 30, 27, 27, 59, 60, 0, 36, 60, 46, 45, 53, 53, 45, 54, 36, 53, 54, 53, 35, 53, 58, 36, 0, 54, 46, 46, 60, 60, 46, 54, 36, 54, 54, 54, 35, 54, 58, 60, 54, 0, 46, 60, 60, 60, 59, 58, 60, 60, 54, 60, 59, 54, 30, 46, 46, 46, 0, 46, 31, 60, 46, 58, 6, 60, 30, 31, 15, 54, 60, 45, 46, 60, 46, 0, 60, 60, 46, 60, 36, 60, 60, 60, 46, 60, 31, 53, 60, 60, 31, 60, 0, 25, 59, 60, 28, 60, 31, 25, 31, 53, 59, 53, 60, 60, 60, 60, 25, 0, 59, 59, 56, 60, 60, 25, 59, 59, 59, 45, 46, 59, 46, 46, 59, 59, 0, 59, 42, 60, 59, 59, 35, 59, 58, 54, 54, 58, 58, 60, 60, 59, 59, 0, 18, 54, 54, 51, 51, 54, 24, 36, 36, 60, 6, 36, 28, 56, 42, 18, 0, 36, 18, 1, 1, 54, 60, 53, 54, 60, 60, 60, 60, 60, 60, 54, 36, 0, 54, 53, 54, 54, 30, 54, 54, 54, 30, 60, 31, 60, 59, 54, 18, 54, 0, 18, 18, 54, 27, 53, 54, 60, 31, 60, 25, 25, 59, 51, 1, 53, 18, 0, 1, 53, 27, 35, 35, 59, 15, 46, 31, 59, 35, 51, 1, 54, 18, 1, 0, 51, 59, 53, 54, 54, 54, 60, 53, 59, 59, 54, 54, 54, 54, 53, 51, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
