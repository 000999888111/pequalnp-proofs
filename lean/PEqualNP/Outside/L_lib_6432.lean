import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6432 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3076330125 : Nat) + (1763914355 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3076330125 : Nat) + (1763914355 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3076330125 : Nat) + (1763914355 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3076330125 : Nat) + (1763914355 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([59, 62, 7, 31, 38, 9, 19, 44, 61, 22, 26, 28, 56, 0, 33] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 63, 63, 63, 63, 57, 51, 63, 63, 63, 58, 63, 58, 58, 57, 63, 0, 63, 63, 54, 63, 63, 60, 63, 54, 58, 60, 60, 60, 63, 63, 63, 0, 23, 39, 15, 23, 47, 63, 23, 30, 30, 63, 6, 39, 63, 63, 23, 0, 63, 27, 27, 63, 63, 30, 30, 30, 63, 30, 63, 63, 54, 39, 63, 0, 47, 55, 46, 63, 54, 58, 60, 60, 34, 39, 57, 63, 15, 27, 47, 0, 27, 40, 57, 30, 27, 13, 57, 8, 1, 51, 63, 23, 27, 55, 27, 0, 63, 63, 23, 27, 30, 58, 17, 51, 63, 60, 47, 63, 46, 40, 63, 0, 60, 60, 60, 60, 60, 40, 40, 63, 63, 63, 63, 63, 57, 63, 60, 0, 63, 63, 60, 60, 60, 57, 63, 54, 23, 30, 54, 30, 23, 60, 63, 0, 30, 30, 60, 6, 55, 58, 58, 30, 30, 58, 27, 27, 60, 63, 30, 0, 30, 58, 10, 58, 63, 60, 30, 30, 60, 13, 30, 60, 60, 30, 30, 0, 60, 8, 60, 58, 60, 63, 63, 60, 57, 58, 60, 60, 60, 58, 60, 0, 40, 57, 58, 60, 6, 30, 34, 8, 17, 40, 60, 6, 10, 8, 40, 0, 1, 57, 63, 39, 63, 39, 1, 51, 40, 57, 55, 58, 60, 57, 1, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
