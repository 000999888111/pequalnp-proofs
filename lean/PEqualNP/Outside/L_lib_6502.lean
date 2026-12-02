import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6502 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2823299883 : Nat) + (2046084487 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2823299883 : Nat) + (2046084487 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2823299883 : Nat) + (2046084487 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2823299883 : Nat) + (2046084487 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([22, 50, 59, 19, 31, 47, 42, 56, 62, 55, 61, 33, 8, 5] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 18, 63, 23, 30, 63, 58, 58, 30, 23, 63, 51, 30, 23, 18, 0, 58, 51, 63, 63, 58, 58, 58, 51, 63, 51, 58, 51, 63, 58, 0, 51, 63, 63, 58, 58, 63, 63, 63, 57, 58, 63, 23, 51, 51, 0, 23, 63, 58, 58, 63, 51, 63, 51, 26, 23, 30, 63, 63, 23, 0, 63, 63, 63, 63, 63, 63, 63, 30, 23, 63, 63, 63, 63, 63, 0, 43, 63, 63, 63, 63, 45, 45, 45, 58, 58, 58, 58, 63, 43, 0, 58, 58, 63, 63, 43, 10, 45, 58, 58, 58, 58, 63, 63, 58, 0, 58, 63, 57, 57, 24, 57, 30, 58, 63, 63, 63, 63, 58, 58, 0, 63, 63, 63, 58, 63, 23, 51, 63, 51, 63, 63, 63, 63, 63, 0, 63, 51, 63, 37, 63, 63, 63, 63, 63, 63, 63, 57, 63, 63, 0, 57, 57, 45, 51, 51, 57, 51, 63, 45, 43, 57, 63, 51, 57, 0, 41, 37, 30, 58, 58, 26, 30, 45, 10, 24, 58, 63, 57, 41, 0, 12, 23, 51, 63, 23, 23, 45, 45, 57, 63, 37, 45, 37, 12, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
