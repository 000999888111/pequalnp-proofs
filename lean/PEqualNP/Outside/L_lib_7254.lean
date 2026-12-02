import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7254 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2001573243 : Nat) + (2149232878 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2001573243 : Nat) + (2149232878 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2001573243 : Nat) + (2149232878 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2001573243 : Nat) + (2149232878 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([52, 15, 63, 6, 34, 45, 49, 3, 5, 10, 12, 16, 30, 25] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 62, 62, 54, 54, 61, 53, 55, 53, 62, 60, 48, 62, 61, 62, 0, 31, 14, 46, 13, 61, 11, 13, 14, 14, 31, 31, 31, 62, 31, 0, 62, 62, 61, 61, 59, 61, 62, 62, 62, 62, 61, 54, 14, 62, 0, 2, 46, 55, 7, 7, 14, 14, 20, 14, 31, 54, 46, 62, 2, 0, 46, 50, 2, 36, 42, 46, 50, 62, 59, 61, 13, 61, 46, 46, 0, 61, 43, 13, 46, 13, 61, 62, 61, 53, 61, 61, 55, 50, 61, 0, 17, 53, 59, 61, 48, 62, 57, 55, 11, 59, 7, 2, 43, 17, 0, 7, 11, 14, 17, 31, 27, 53, 13, 61, 7, 36, 13, 53, 7, 0, 14, 13, 21, 31, 21, 62, 14, 62, 14, 42, 46, 59, 11, 14, 0, 14, 2, 14, 27, 60, 14, 62, 14, 46, 13, 61, 14, 13, 14, 0, 20, 14, 13, 48, 31, 62, 20, 50, 61, 48, 17, 21, 2, 20, 0, 20, 17, 62, 31, 62, 14, 62, 62, 62, 31, 31, 14, 14, 20, 0, 31, 61, 31, 61, 31, 59, 61, 57, 27, 21, 27, 13, 17, 31, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
