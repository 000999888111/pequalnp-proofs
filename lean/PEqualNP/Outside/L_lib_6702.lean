import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6702 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3684640238 : Nat) + (220591810 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3684640238 : Nat) + (220591810 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3684640238 : Nat) + (220591810 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3684640238 : Nat) + (220591810 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([53, 8, 13, 41, 20, 30, 42, 44, 59, 56, 25, 1, 23, 18, 6] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 61, 61, 61, 52, 63, 63, 61, 63, 61, 61, 49, 55, 55, 55, 61, 0, 12, 40, 12, 26, 40, 40, 57, 40, 9, 9, 29, 26, 14, 61, 12, 0, 9, 29, 29, 43, 12, 63, 61, 29, 9, 29, 29, 15, 61, 40, 9, 0, 61, 63, 43, 40, 57, 57, 57, 9, 63, 57, 43, 52, 12, 29, 61, 0, 22, 62, 60, 63, 60, 29, 21, 22, 22, 22, 63, 26, 29, 63, 22, 0, 62, 62, 63, 62, 29, 29, 22, 26, 22, 63, 40, 43, 43, 62, 62, 0, 40, 43, 40, 57, 43, 63, 34, 34, 61, 40, 12, 40, 60, 62, 40, 0, 63, 60, 61, 40, 63, 62, 36, 63, 57, 63, 57, 63, 63, 43, 63, 0, 57, 57, 57, 63, 51, 63, 61, 40, 61, 57, 60, 62, 40, 60, 57, 0, 57, 57, 63, 26, 62, 61, 9, 29, 57, 29, 29, 57, 61, 57, 57, 0, 9, 29, 26, 29, 49, 9, 9, 9, 21, 29, 43, 40, 57, 57, 9, 0, 21, 0, 4, 55, 29, 29, 63, 22, 22, 63, 63, 63, 63, 29, 21, 0, 22, 22, 55, 26, 29, 57, 22, 26, 34, 62, 51, 26, 26, 0, 22, 0, 22, 55, 14, 15, 43, 22, 22, 34, 36, 63, 62, 29, 4, 22, 22, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
