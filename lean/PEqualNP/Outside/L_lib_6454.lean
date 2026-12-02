import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6454 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3719439318 : Nat) + (2418370001 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3719439318 : Nat) + (2418370001 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3719439318 : Nat) + (2418370001 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3719439318 : Nat) + (2418370001 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([2, 45, 50, 53, 17, 9, 60, 20, 63, 23, 39, 36, 40, 46, 24, 27] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 47, 34, 55, 19, 11, 62, 22, 62, 22, 35, 34, 34, 34, 18, 19, 47, 0, 62, 61, 61, 41, 61, 61, 61, 61, 47, 44, 44, 47, 61, 61, 34, 62, 0, 55, 51, 59, 62, 54, 62, 55, 55, 54, 58, 62, 58, 59, 55, 61, 55, 0, 49, 61, 61, 52, 61, 55, 55, 52, 61, 62, 61, 61, 19, 61, 51, 49, 0, 25, 61, 16, 61, 19, 55, 52, 57, 62, 25, 25, 11, 41, 59, 61, 25, 0, 61, 29, 61, 29, 47, 44, 41, 47, 25, 25, 62, 61, 62, 61, 61, 61, 0, 52, 62, 62, 62, 52, 56, 62, 56, 62, 22, 61, 54, 52, 16, 29, 52, 0, 62, 22, 55, 52, 56, 62, 16, 29, 62, 61, 62, 61, 61, 61, 62, 62, 0, 55, 55, 62, 62, 62, 62, 59, 22, 61, 55, 55, 19, 29, 62, 22, 55, 0, 55, 55, 62, 62, 29, 19, 35, 47, 55, 55, 55, 47, 62, 55, 55, 55, 0, 37, 47, 47, 62, 59, 34, 44, 54, 52, 52, 44, 52, 52, 62, 55, 37, 0, 44, 44, 56, 62, 34, 44, 58, 61, 57, 41, 56, 56, 62, 62, 47, 44, 0, 44, 56, 59, 34, 47, 62, 62, 62, 47, 62, 62, 62, 62, 47, 44, 44, 0, 62, 62, 18, 61, 58, 61, 25, 25, 56, 16, 62, 29, 62, 56, 56, 62, 0, 25, 19, 61, 59, 61, 25, 25, 62, 29, 59, 19, 59, 62, 59, 62, 25, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
