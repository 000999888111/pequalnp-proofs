import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6448 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2318510049 : Nat) + (1806656553 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2318510049 : Nat) + (1806656553 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2318510049 : Nat) + (1806656553 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2318510049 : Nat) + (1806656553 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([6, 35, 62, 42, 8, 20, 32, 50, 55, 56, 59, 31, 61, 13] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 39, 54, 38, 14, 22, 38, 54, 54, 60, 63, 30, 63, 14, 39, 0, 63, 43, 43, 54, 34, 34, 39, 58, 43, 63, 63, 47, 54, 63, 0, 58, 60, 60, 60, 58, 63, 60, 63, 63, 63, 63, 38, 43, 58, 0, 40, 60, 40, 58, 63, 58, 58, 63, 63, 47, 14, 43, 60, 40, 0, 28, 40, 58, 63, 40, 58, 30, 60, 12, 22, 54, 60, 60, 28, 0, 52, 54, 54, 60, 63, 30, 60, 29, 38, 34, 60, 40, 40, 52, 0, 34, 54, 40, 58, 63, 60, 44, 54, 34, 58, 58, 58, 54, 34, 0, 54, 58, 58, 63, 63, 63, 54, 39, 63, 63, 63, 54, 54, 54, 0, 63, 63, 63, 63, 63, 60, 58, 60, 58, 40, 60, 40, 58, 63, 0, 58, 63, 60, 60, 63, 43, 63, 58, 58, 63, 58, 58, 63, 58, 0, 63, 63, 63, 30, 63, 63, 63, 30, 30, 63, 63, 63, 63, 63, 0, 63, 29, 63, 63, 63, 63, 60, 60, 60, 63, 63, 60, 63, 63, 0, 29, 14, 47, 63, 47, 12, 29, 44, 63, 63, 60, 63, 29, 29, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
