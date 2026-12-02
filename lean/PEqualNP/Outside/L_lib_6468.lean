import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6468 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3330211466 : Nat) + (2610060237 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3330211466 : Nat) + (2610060237 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3330211466 : Nat) + (2610060237 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3330211466 : Nat) + (2610060237 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([21, 52, 32, 49, 55, 38, 56, 59, 7, 9, 12, 19, 31, 10, 22] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 53, 0, 53, 23, 4, 16, 23, 5, 5, 4, 23, 23, 0, 23, 53, 0, 36, 48, 53, 36, 48, 48, 4, 0, 4, 16, 23, 0, 54, 0, 36, 0, 33, 33, 36, 48, 33, 0, 0, 0, 0, 0, 0, 0, 53, 48, 33, 0, 51, 33, 48, 51, 5, 33, 0, 51, 23, 0, 16, 23, 53, 33, 51, 0, 54, 48, 51, 23, 5, 4, 23, 23, 2, 23, 4, 36, 36, 33, 54, 0, 36, 42, 6, 0, 4, 2, 6, 2, 6, 16, 48, 48, 48, 48, 36, 0, 58, 0, 8, 8, 16, 24, 8, 16, 23, 48, 33, 51, 51, 42, 58, 0, 23, 27, 8, 27, 27, 27, 23, 5, 4, 0, 5, 23, 6, 0, 23, 0, 5, 4, 23, 23, 2, 6, 5, 0, 0, 33, 5, 0, 8, 27, 5, 0, 8, 27, 27, 8, 0, 4, 4, 0, 0, 4, 4, 8, 8, 4, 8, 0, 0, 28, 8, 4, 23, 16, 0, 51, 23, 2, 16, 27, 23, 27, 0, 0, 23, 2, 23, 23, 23, 0, 23, 23, 6, 24, 27, 23, 27, 28, 23, 0, 27, 23, 0, 0, 0, 0, 2, 2, 8, 27, 2, 8, 8, 2, 27, 0, 2, 23, 54, 0, 16, 23, 6, 16, 23, 6, 0, 4, 23, 23, 2, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
