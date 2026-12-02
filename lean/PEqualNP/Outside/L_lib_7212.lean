import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7212 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2604887962 : Nat) + (3383087716 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2604887962 : Nat) + (3383087716 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2604887962 : Nat) + (3383087716 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2604887962 : Nat) + (3383087716 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 17 (fun j i => Nat.testBit (([4, 22, 7, 13, 41, 28, 37, 44, 14, 38, 50, 55, 47, 56, 8, 1, 27] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 20, 6, 12, 45, 20, 36, 36, 12, 36, 54, 54, 45, 60, 12, 5, 30, 20, 0, 23, 30, 61, 30, 54, 60, 30, 54, 54, 54, 54, 60, 30, 23, 30, 6, 23, 0, 15, 45, 30, 39, 45, 15, 39, 54, 39, 39, 61, 15, 5, 23, 12, 30, 15, 0, 45, 29, 45, 45, 15, 45, 61, 61, 45, 61, 12, 5, 29, 45, 61, 45, 45, 0, 61, 45, 45, 45, 45, 58, 61, 45, 57, 40, 33, 57, 20, 30, 30, 29, 61, 0, 61, 60, 30, 60, 60, 61, 61, 60, 12, 29, 30, 36, 54, 39, 45, 45, 61, 0, 45, 45, 39, 54, 39, 45, 61, 45, 33, 61, 36, 60, 45, 45, 45, 60, 45, 0, 12, 36, 60, 61, 45, 60, 40, 45, 61, 12, 30, 15, 15, 45, 30, 45, 12, 0, 6, 58, 54, 15, 60, 12, 15, 30, 36, 54, 39, 45, 45, 60, 39, 36, 6, 0, 54, 54, 39, 60, 42, 39, 58, 54, 54, 54, 61, 58, 60, 54, 60, 58, 54, 0, 54, 58, 58, 58, 51, 58, 54, 54, 39, 61, 61, 61, 39, 61, 54, 54, 54, 0, 39, 61, 61, 51, 51, 45, 54, 39, 45, 45, 61, 45, 45, 15, 39, 58, 39, 0, 61, 45, 45, 43, 60, 60, 61, 61, 57, 60, 61, 60, 60, 60, 58, 61, 61, 0, 40, 57, 58, 12, 30, 15, 12, 40, 12, 45, 40, 12, 42, 58, 61, 45, 40, 0, 0, 26, 5, 23, 5, 5, 33, 29, 33, 45, 15, 39, 51, 51, 45, 57, 0, 0, 19, 30, 30, 23, 29, 57, 30, 61, 61, 30, 58, 58, 51, 43, 58, 26, 19, 0] : List Nat).getD (j.val * 17 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
