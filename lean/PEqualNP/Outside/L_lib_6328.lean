import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6328 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1026364989 : Nat) + (3374209980 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1026364989 : Nat) + (3374209980 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1026364989 : Nat) + (3374209980 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1026364989 : Nat) + (3374209980 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([9, 49, 52, 29, 5, 12, 39, 40, 43, 46, 63, 0, 10, 24, 27, 34] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 57, 61, 25, 13, 13, 47, 8, 11, 47, 61, 8, 11, 25, 25, 42, 57, 0, 53, 61, 53, 61, 55, 57, 57, 61, 61, 48, 58, 57, 57, 48, 61, 53, 0, 61, 53, 60, 55, 60, 61, 60, 61, 48, 60, 60, 61, 54, 25, 61, 61, 0, 13, 13, 61, 61, 61, 61, 61, 25, 31, 25, 31, 61, 13, 53, 53, 13, 0, 13, 7, 45, 47, 47, 61, 1, 15, 25, 31, 38, 13, 61, 60, 13, 13, 0, 47, 8, 47, 14, 61, 8, 14, 8, 31, 42, 47, 55, 55, 61, 7, 47, 0, 47, 47, 47, 55, 38, 47, 61, 55, 38, 8, 57, 60, 61, 45, 8, 47, 0, 42, 42, 61, 32, 42, 8, 58, 42, 11, 57, 61, 61, 47, 47, 47, 42, 0, 47, 47, 42, 42, 58, 11, 42, 47, 61, 60, 61, 47, 14, 47, 42, 47, 0, 47, 42, 42, 60, 58, 42, 61, 61, 61, 61, 61, 61, 55, 61, 47, 47, 0, 61, 58, 61, 31, 58, 8, 48, 48, 25, 1, 8, 38, 32, 42, 42, 61, 0, 8, 8, 25, 32, 11, 58, 60, 31, 15, 14, 47, 42, 42, 42, 58, 8, 0, 8, 11, 42, 25, 57, 60, 25, 25, 8, 61, 8, 58, 60, 61, 8, 8, 0, 25, 58, 25, 57, 61, 31, 31, 31, 55, 58, 11, 58, 31, 25, 11, 25, 0, 58, 42, 48, 54, 61, 38, 42, 38, 42, 42, 42, 58, 32, 42, 58, 58, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
