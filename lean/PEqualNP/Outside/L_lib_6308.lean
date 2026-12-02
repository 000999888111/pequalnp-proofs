import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6308 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1915067656 : Nat) + (3554266666 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1915067656 : Nat) + (3554266666 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1915067656 : Nat) + (3554266666 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1915067656 : Nat) + (3554266666 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([18, 21, 25, 37, 12, 30, 41, 3, 10, 15, 46, 51, 54, 48] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 23, 27, 53, 26, 26, 59, 19, 26, 31, 58, 50, 50, 50, 23, 0, 17, 53, 20, 31, 61, 23, 31, 31, 61, 53, 53, 53, 27, 17, 0, 61, 24, 31, 9, 27, 27, 31, 61, 59, 61, 49, 53, 53, 61, 0, 45, 61, 45, 39, 45, 45, 45, 53, 53, 53, 26, 20, 24, 45, 0, 14, 45, 14, 14, 14, 44, 61, 44, 44, 26, 31, 31, 61, 14, 0, 61, 31, 26, 31, 14, 59, 22, 58, 59, 61, 9, 45, 45, 61, 0, 9, 40, 45, 45, 59, 61, 49, 19, 23, 27, 39, 14, 31, 9, 0, 2, 7, 39, 19, 50, 50, 26, 31, 27, 45, 14, 26, 40, 2, 0, 14, 14, 59, 58, 58, 31, 31, 31, 45, 14, 31, 45, 7, 14, 0, 14, 59, 39, 61, 58, 61, 61, 45, 44, 14, 45, 39, 14, 14, 0, 59, 38, 58, 50, 53, 59, 53, 61, 59, 59, 19, 59, 59, 59, 0, 50, 50, 50, 53, 61, 53, 44, 22, 61, 50, 58, 39, 38, 50, 0, 50, 50, 53, 49, 53, 44, 58, 49, 50, 58, 61, 58, 50, 50, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
