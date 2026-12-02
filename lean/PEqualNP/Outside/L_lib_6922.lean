import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6922 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2621937830 : Nat) + (1799321549 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2621937830 : Nat) + (1799321549 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2621937830 : Nat) + (1799321549 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2621937830 : Nat) + (1799321549 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([22, 26, 28, 62, 1, 2, 7, 11, 35, 16, 52, 59, 61, 44, 32] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 30, 30, 54, 23, 6, 23, 30, 55, 20, 54, 63, 63, 60, 54, 30, 0, 30, 58, 25, 10, 30, 10, 58, 24, 60, 58, 63, 60, 58, 30, 30, 0, 60, 29, 30, 30, 30, 63, 24, 60, 63, 60, 60, 60, 54, 58, 60, 0, 63, 58, 63, 63, 63, 60, 60, 63, 63, 60, 60, 23, 25, 29, 63, 0, 3, 3, 9, 33, 0, 37, 43, 37, 37, 33, 6, 10, 30, 58, 3, 0, 6, 10, 3, 0, 54, 58, 63, 36, 0, 23, 30, 30, 63, 3, 6, 0, 3, 3, 23, 55, 63, 63, 47, 37, 30, 10, 30, 63, 9, 10, 3, 0, 43, 25, 63, 43, 63, 47, 43, 55, 58, 63, 63, 33, 3, 3, 43, 0, 33, 55, 43, 63, 47, 33, 20, 24, 24, 60, 0, 0, 23, 25, 33, 0, 20, 58, 60, 60, 0, 54, 60, 60, 60, 37, 54, 55, 63, 55, 20, 0, 63, 60, 60, 36, 63, 58, 63, 63, 43, 58, 63, 43, 43, 58, 63, 0, 63, 63, 58, 63, 63, 60, 63, 37, 63, 63, 63, 63, 60, 60, 63, 0, 60, 60, 60, 60, 60, 60, 37, 36, 47, 47, 47, 60, 60, 63, 60, 0, 36, 54, 58, 60, 60, 33, 0, 37, 43, 33, 0, 36, 58, 60, 36, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
