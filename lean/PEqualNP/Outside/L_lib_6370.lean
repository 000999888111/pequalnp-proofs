import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6370 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1666925545 : Nat) + (1843890469 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1666925545 : Nat) + (1843890469 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1666925545 : Nat) + (1843890469 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1666925545 : Nat) + (1843890469 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([47, 59, 19, 7, 37, 55, 61, 14, 20, 49, 62, 34, 9, 0] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 63, 63, 39, 45, 63, 63, 46, 63, 63, 63, 46, 45, 46, 63, 0, 51, 63, 63, 63, 63, 63, 63, 57, 63, 51, 57, 57, 63, 51, 0, 23, 51, 51, 63, 31, 23, 51, 63, 51, 27, 18, 39, 63, 23, 0, 39, 39, 63, 15, 23, 51, 63, 39, 15, 4, 45, 63, 51, 39, 0, 39, 45, 46, 52, 33, 63, 39, 45, 36, 63, 63, 51, 39, 39, 0, 63, 63, 52, 51, 63, 51, 63, 52, 63, 63, 63, 63, 45, 63, 0, 63, 60, 57, 63, 63, 57, 60, 46, 63, 31, 15, 46, 63, 63, 0, 28, 63, 46, 46, 15, 12, 63, 63, 23, 23, 52, 52, 60, 28, 0, 52, 60, 52, 28, 4, 63, 57, 51, 51, 33, 51, 57, 63, 52, 0, 63, 51, 57, 33, 63, 63, 63, 63, 63, 63, 63, 46, 60, 63, 0, 46, 63, 60, 46, 51, 51, 39, 39, 51, 63, 46, 52, 51, 46, 0, 42, 2, 45, 57, 27, 15, 45, 63, 57, 15, 28, 57, 63, 42, 0, 1, 46, 57, 18, 4, 36, 52, 60, 12, 4, 33, 60, 2, 1, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
