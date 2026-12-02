import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6572 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2603080511 : Nat) + (1797086864 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2603080511 : Nat) + (1797086864 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2603080511 : Nat) + (1797086864 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2603080511 : Nat) + (1797086864 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([39, 61, 62, 42, 51, 52, 14, 28, 56, 18, 4, 21, 3, 41, 31] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 63, 63, 47, 55, 55, 47, 63, 63, 55, 38, 55, 35, 47, 63, 63, 0, 63, 63, 63, 60, 63, 60, 60, 63, 60, 53, 63, 45, 63, 63, 63, 0, 58, 63, 60, 30, 60, 60, 58, 60, 63, 63, 63, 63, 47, 63, 58, 0, 58, 60, 10, 60, 58, 58, 40, 63, 35, 40, 63, 55, 63, 63, 58, 0, 55, 63, 63, 58, 19, 55, 55, 35, 49, 63, 55, 60, 60, 60, 55, 0, 60, 60, 60, 54, 20, 53, 55, 60, 63, 47, 63, 30, 10, 63, 60, 0, 30, 60, 30, 6, 30, 10, 47, 30, 63, 60, 60, 60, 63, 60, 30, 0, 60, 30, 20, 29, 30, 60, 30, 63, 60, 60, 58, 58, 60, 60, 60, 0, 58, 60, 60, 58, 40, 63, 55, 63, 58, 58, 19, 54, 30, 30, 58, 0, 22, 23, 19, 58, 30, 38, 60, 60, 40, 55, 20, 6, 20, 60, 22, 0, 20, 7, 45, 30, 55, 53, 63, 63, 55, 53, 30, 29, 60, 23, 20, 0, 23, 53, 29, 35, 63, 63, 35, 35, 55, 10, 30, 58, 19, 7, 23, 0, 35, 23, 47, 45, 63, 40, 49, 60, 47, 60, 40, 58, 45, 53, 35, 0, 63, 63, 63, 63, 63, 63, 63, 30, 30, 63, 30, 30, 29, 23, 63, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
