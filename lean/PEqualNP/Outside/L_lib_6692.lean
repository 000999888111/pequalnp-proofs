import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6692 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2117681900 : Nat) + (2266037346 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2117681900 : Nat) + (2266037346 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2117681900 : Nat) + (2266037346 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2117681900 : Nat) + (2266037346 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([9, 16, 52, 33, 57, 63, 5, 29, 2, 19, 38, 30, 43, 58, 44] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 24, 61, 41, 41, 61, 13, 13, 11, 17, 41, 31, 41, 59, 41, 24, 0, 48, 49, 49, 62, 17, 24, 18, 18, 54, 24, 59, 50, 60, 61, 48, 0, 53, 61, 62, 53, 61, 54, 55, 54, 62, 62, 62, 60, 41, 49, 53, 0, 49, 61, 1, 61, 35, 51, 39, 62, 41, 59, 41, 41, 49, 61, 49, 0, 61, 61, 61, 59, 59, 62, 62, 59, 59, 61, 61, 62, 62, 61, 61, 0, 61, 61, 62, 59, 62, 62, 59, 62, 62, 13, 17, 53, 1, 61, 61, 0, 13, 4, 23, 39, 31, 41, 62, 36, 13, 24, 61, 61, 61, 61, 13, 0, 31, 31, 62, 31, 61, 62, 61, 11, 18, 54, 35, 59, 62, 4, 31, 0, 18, 34, 22, 35, 50, 40, 17, 18, 55, 51, 59, 59, 23, 31, 18, 0, 55, 31, 59, 59, 62, 41, 54, 54, 39, 62, 62, 39, 62, 34, 55, 0, 62, 39, 62, 36, 31, 24, 62, 62, 62, 62, 31, 31, 22, 31, 62, 0, 62, 62, 62, 41, 59, 62, 41, 59, 59, 41, 61, 35, 59, 39, 62, 0, 59, 41, 59, 50, 62, 59, 59, 62, 62, 62, 50, 59, 62, 62, 59, 0, 62, 41, 60, 60, 41, 61, 62, 36, 61, 40, 62, 36, 62, 41, 62, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
