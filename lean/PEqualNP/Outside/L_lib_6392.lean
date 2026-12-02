import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6392 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1120855900 : Nat) + (2741748669 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1120855900 : Nat) + (2741748669 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1120855900 : Nat) + (2741748669 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1120855900 : Nat) + (2741748669 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([54, 4, 30, 10, 13, 46, 63, 23, 39, 34, 51, 53, 25, 40] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 52, 62, 62, 62, 62, 62, 55, 55, 50, 55, 55, 62, 62, 52, 0, 28, 12, 12, 44, 62, 21, 38, 38, 55, 52, 29, 44, 62, 28, 0, 26, 31, 62, 62, 31, 62, 62, 62, 62, 31, 62, 62, 12, 26, 0, 12, 42, 62, 31, 43, 42, 59, 62, 27, 42, 62, 12, 31, 12, 0, 45, 45, 31, 45, 45, 59, 45, 29, 45, 62, 44, 62, 42, 45, 0, 62, 62, 38, 42, 62, 62, 62, 44, 62, 62, 62, 62, 45, 62, 0, 55, 55, 62, 59, 55, 59, 62, 55, 21, 31, 31, 31, 62, 55, 0, 55, 55, 55, 55, 31, 62, 55, 38, 62, 43, 45, 38, 55, 55, 0, 38, 55, 55, 59, 45, 50, 38, 62, 42, 45, 42, 62, 55, 38, 0, 50, 55, 59, 42, 55, 55, 62, 59, 59, 62, 59, 55, 55, 50, 0, 55, 59, 59, 55, 52, 62, 62, 45, 62, 55, 55, 55, 55, 55, 0, 29, 60, 62, 29, 31, 27, 29, 62, 59, 31, 59, 59, 59, 29, 0, 24, 62, 44, 62, 42, 45, 44, 62, 62, 45, 42, 59, 60, 24, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
