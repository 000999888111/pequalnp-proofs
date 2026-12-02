import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6640 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2091899260 : Nat) + (776819743 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2091899260 : Nat) + (776819743 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2091899260 : Nat) + (776819743 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2091899260 : Nat) + (776819743 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([8, 54, 5, 6, 15, 23, 16, 29, 57, 30, 36, 46, 33, 58, 3] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 62, 13, 10, 13, 31, 24, 25, 56, 24, 40, 40, 41, 56, 10, 62, 0, 55, 38, 63, 55, 52, 63, 63, 62, 52, 62, 55, 62, 55, 13, 55, 0, 7, 13, 7, 20, 13, 53, 31, 37, 47, 37, 63, 7, 10, 38, 7, 0, 7, 22, 22, 31, 63, 22, 38, 38, 39, 62, 7, 13, 63, 13, 7, 0, 31, 31, 31, 63, 31, 47, 47, 47, 63, 7, 31, 55, 7, 22, 31, 0, 22, 31, 63, 31, 55, 63, 55, 63, 7, 24, 52, 20, 22, 31, 22, 0, 25, 56, 24, 52, 62, 49, 56, 1, 25, 63, 13, 31, 31, 31, 25, 0, 25, 31, 60, 63, 53, 63, 31, 56, 63, 53, 63, 63, 63, 56, 25, 0, 63, 60, 63, 49, 56, 49, 24, 62, 31, 22, 31, 31, 24, 31, 63, 0, 62, 62, 63, 62, 31, 40, 52, 37, 38, 47, 55, 52, 60, 60, 62, 0, 38, 37, 62, 39, 40, 62, 47, 38, 47, 63, 62, 63, 63, 62, 38, 0, 47, 62, 47, 41, 55, 37, 39, 47, 55, 49, 53, 49, 63, 37, 47, 0, 56, 1, 56, 62, 63, 62, 63, 63, 56, 63, 56, 62, 62, 62, 56, 0, 43, 10, 55, 7, 7, 7, 7, 1, 31, 49, 31, 39, 47, 1, 43, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
