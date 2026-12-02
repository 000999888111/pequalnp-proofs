import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7138 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1979419502 : Nat) + (3224766909 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1979419502 : Nat) + (3224766909 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1979419502 : Nat) + (3224766909 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1979419502 : Nat) + (3224766909 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([15, 50, 63, 32, 2, 43, 39, 8, 26, 29, 16, 49, 52, 5, 19, 22] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 59, 47, 47, 14, 47, 47, 14, 31, 31, 31, 61, 61, 13, 31, 31, 59, 0, 59, 48, 18, 59, 55, 58, 58, 61, 48, 51, 54, 55, 51, 54, 47, 59, 0, 61, 59, 59, 55, 61, 59, 61, 61, 61, 61, 61, 59, 55, 47, 48, 61, 0, 0, 42, 38, 0, 58, 61, 48, 48, 48, 33, 51, 54, 14, 18, 59, 0, 0, 42, 38, 10, 18, 31, 18, 51, 54, 7, 18, 18, 47, 59, 59, 42, 42, 0, 47, 42, 59, 61, 59, 59, 61, 47, 59, 59, 47, 55, 55, 38, 38, 47, 0, 47, 59, 61, 55, 55, 55, 7, 55, 55, 14, 58, 61, 0, 10, 42, 47, 0, 10, 25, 0, 57, 60, 13, 27, 18, 31, 58, 59, 58, 18, 59, 59, 10, 0, 31, 18, 59, 60, 31, 27, 18, 31, 61, 61, 61, 31, 61, 61, 25, 31, 0, 25, 61, 61, 13, 31, 31, 31, 48, 61, 48, 18, 59, 55, 0, 18, 25, 0, 48, 48, 4, 18, 18, 61, 51, 61, 48, 51, 59, 55, 57, 59, 61, 48, 0, 48, 33, 51, 55, 61, 54, 61, 48, 54, 61, 55, 60, 60, 61, 48, 48, 0, 4, 55, 54, 13, 55, 61, 33, 7, 47, 7, 13, 31, 13, 4, 33, 4, 0, 7, 7, 31, 51, 59, 51, 18, 59, 55, 27, 27, 31, 18, 51, 55, 7, 0, 18, 31, 54, 55, 54, 18, 59, 55, 18, 18, 31, 18, 55, 54, 7, 18, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
