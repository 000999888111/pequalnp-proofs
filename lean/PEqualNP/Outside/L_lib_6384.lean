import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6384 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1891473630 : Nat) + (2628829768 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1891473630 : Nat) + (2628829768 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1891473630 : Nat) + (2628829768 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1891473630 : Nat) + (2628829768 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([41, 1, 35, 30, 58, 11, 12, 16, 60, 29, 6, 46, 19, 63, 53] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 33, 43, 62, 57, 43, 45, 57, 61, 61, 45, 45, 57, 61, 61, 33, 0, 33, 31, 57, 9, 13, 17, 61, 25, 5, 45, 17, 61, 49, 43, 33, 0, 62, 51, 43, 45, 51, 62, 61, 39, 43, 51, 51, 51, 62, 31, 62, 0, 62, 31, 14, 26, 62, 31, 22, 62, 31, 62, 62, 57, 57, 51, 62, 0, 43, 62, 56, 62, 62, 62, 62, 51, 62, 62, 43, 9, 43, 31, 43, 0, 14, 27, 62, 31, 14, 43, 27, 43, 61, 45, 13, 45, 14, 62, 14, 0, 24, 44, 13, 14, 44, 31, 62, 61, 57, 17, 51, 26, 56, 27, 24, 0, 56, 25, 22, 62, 17, 62, 49, 61, 61, 62, 62, 62, 62, 44, 56, 0, 61, 62, 62, 62, 62, 61, 61, 25, 61, 31, 62, 31, 13, 25, 61, 0, 31, 62, 31, 61, 61, 45, 5, 39, 22, 62, 14, 14, 22, 62, 31, 0, 14, 22, 62, 54, 45, 45, 43, 62, 62, 43, 44, 62, 62, 62, 14, 0, 62, 62, 62, 57, 17, 51, 31, 51, 27, 31, 17, 62, 31, 22, 62, 0, 51, 51, 61, 61, 51, 62, 62, 43, 62, 62, 62, 61, 62, 62, 51, 0, 61, 61, 49, 51, 62, 62, 61, 61, 49, 61, 61, 54, 62, 51, 61, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
