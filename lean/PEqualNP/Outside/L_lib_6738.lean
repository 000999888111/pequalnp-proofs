import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6738 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 17 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1114478265 : Nat) + (3684779924 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1114478265 : Nat) + (3684779924 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1114478265 : Nat) + (3684779924 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1114478265 : Nat) + (3684779924 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 18 (fun j i => Nat.testBit (([10, 34, 12, 36, 0, 15, 3, 5, 18, 30, 46, 39, 53, 48, 60, 63, 40, 9] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 2, 8, 2, 2, 11, 2, 1, 2, 14, 14, 2, 1, 2, 8, 11, 8, 8, 2, 0, 2, 32, 2, 2, 2, 1, 2, 2, 38, 35, 32, 32, 32, 35, 32, 1, 8, 2, 0, 44, 8, 13, 1, 13, 2, 14, 14, 6, 13, 8, 28, 13, 8, 8, 2, 32, 44, 0, 32, 6, 1, 37, 2, 6, 38, 37, 37, 32, 44, 37, 32, 1, 2, 2, 8, 32, 0, 1, 1, 1, 2, 2, 2, 1, 1, 32, 8, 1, 8, 1, 11, 2, 13, 6, 1, 0, 11, 13, 2, 14, 14, 47, 13, 1, 13, 31, 8, 11, 2, 2, 1, 1, 1, 11, 0, 1, 2, 2, 2, 35, 1, 1, 1, 11, 1, 1, 1, 1, 13, 37, 1, 13, 1, 0, 1, 6, 6, 37, 37, 1, 13, 13, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 26, 2, 2, 17, 50, 20, 23, 2, 1, 14, 2, 14, 6, 2, 14, 2, 6, 26, 0, 14, 6, 20, 20, 28, 31, 8, 8, 14, 38, 14, 38, 2, 14, 2, 6, 2, 14, 0, 38, 37, 32, 44, 47, 44, 8, 2, 35, 6, 37, 1, 47, 35, 37, 2, 6, 38, 0, 37, 32, 37, 47, 32, 1, 1, 32, 13, 37, 1, 13, 1, 37, 17, 20, 37, 37, 0, 49, 52, 61, 32, 1, 2, 32, 8, 32, 32, 1, 1, 1, 50, 20, 32, 32, 49, 0, 52, 49, 32, 1, 8, 32, 28, 44, 8, 13, 1, 13, 20, 28, 44, 37, 52, 52, 0, 61, 44, 8, 11, 35, 13, 37, 1, 31, 11, 13, 23, 31, 47, 47, 61, 49, 61, 0, 43, 11, 8, 32, 8, 32, 8, 8, 1, 1, 2, 8, 44, 32, 32, 32, 44, 43, 0, 8, 8, 1, 8, 1, 1, 11, 1, 1, 1, 8, 8, 1, 1, 1, 8, 11, 8, 0] : List Nat).getD (j.val * 18 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
