import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6460 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4063680171 : Nat) + (2849115095 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((4063680171 : Nat) + (2849115095 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((4063680171 : Nat) + (2849115095 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((4063680171 : Nat) + (2849115095 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([18, 10, 56, 12, 15, 3, 0, 49, 9, 43, 21, 61, 34, 52, 39] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 2, 16, 2, 2, 2, 2, 16, 2, 2, 16, 16, 2, 16, 2, 2, 0, 8, 8, 11, 2, 2, 2, 8, 11, 2, 8, 2, 2, 2, 16, 8, 0, 8, 8, 2, 8, 48, 8, 42, 16, 57, 42, 48, 35, 2, 8, 8, 0, 13, 2, 4, 4, 8, 8, 4, 13, 2, 4, 4, 2, 11, 8, 13, 0, 11, 2, 11, 11, 11, 13, 13, 2, 4, 47, 2, 2, 2, 2, 11, 0, 2, 19, 11, 11, 19, 11, 2, 2, 35, 2, 2, 8, 4, 2, 2, 0, 16, 8, 2, 4, 4, 2, 4, 2, 16, 2, 48, 4, 11, 19, 16, 0, 57, 35, 53, 53, 35, 48, 35, 2, 8, 8, 8, 11, 11, 8, 57, 0, 11, 13, 13, 2, 4, 11, 2, 11, 42, 8, 11, 11, 2, 35, 11, 0, 11, 45, 35, 35, 35, 16, 2, 16, 4, 13, 19, 4, 53, 13, 11, 0, 53, 2, 53, 23, 16, 8, 57, 13, 13, 11, 4, 53, 13, 45, 53, 0, 35, 53, 37, 2, 2, 42, 2, 2, 2, 2, 35, 2, 35, 2, 35, 0, 48, 35, 16, 2, 48, 4, 4, 2, 4, 48, 4, 35, 53, 53, 48, 0, 37, 2, 2, 35, 4, 47, 35, 2, 35, 11, 35, 23, 37, 35, 37, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
