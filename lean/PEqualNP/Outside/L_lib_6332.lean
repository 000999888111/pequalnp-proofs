import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6332 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((225584100 : Nat) + (1804054433 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((225584100 : Nat) + (1804054433 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((225584100 : Nat) + (1804054433 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((225584100 : Nat) + (1804054433 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([62, 2, 22, 50, 55, 7, 21, 32, 49, 42, 47, 61, 13, 8, 26, 59] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 58, 54, 58, 63, 63, 63, 60, 63, 58, 63, 63, 63, 60, 58, 63, 58, 0, 18, 34, 54, 3, 23, 34, 51, 34, 46, 63, 15, 10, 18, 58, 54, 18, 0, 54, 54, 23, 23, 54, 54, 58, 63, 63, 31, 30, 30, 63, 58, 34, 54, 0, 54, 54, 54, 34, 51, 58, 63, 63, 63, 58, 58, 58, 63, 54, 54, 54, 0, 23, 53, 54, 53, 63, 63, 63, 63, 63, 63, 63, 63, 3, 23, 54, 23, 0, 23, 38, 53, 46, 15, 63, 15, 15, 31, 63, 63, 23, 23, 54, 53, 23, 0, 53, 53, 63, 63, 53, 29, 29, 31, 63, 60, 34, 54, 34, 54, 38, 53, 0, 33, 34, 46, 60, 44, 0, 58, 58, 63, 51, 54, 51, 53, 53, 53, 33, 0, 58, 63, 53, 53, 33, 58, 51, 58, 34, 58, 58, 63, 46, 63, 34, 58, 0, 46, 63, 46, 10, 58, 58, 63, 46, 63, 63, 63, 15, 63, 46, 63, 46, 0, 63, 15, 46, 63, 63, 63, 63, 63, 63, 63, 63, 53, 60, 53, 63, 63, 0, 29, 60, 63, 63, 63, 15, 31, 63, 63, 15, 29, 44, 53, 46, 15, 29, 0, 12, 31, 63, 60, 10, 30, 58, 63, 15, 29, 0, 33, 10, 46, 60, 12, 0, 10, 58, 58, 18, 30, 58, 63, 31, 31, 58, 58, 58, 63, 63, 31, 10, 0, 58, 63, 58, 63, 58, 63, 63, 63, 58, 51, 58, 63, 63, 63, 58, 58, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
