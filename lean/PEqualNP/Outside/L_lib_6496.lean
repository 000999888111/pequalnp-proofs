import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6496 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4168741829 : Nat) + (3382036182 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((4168741829 : Nat) + (3382036182 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((4168741829 : Nat) + (3382036182 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((4168741829 : Nat) + (3382036182 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([19, 33, 56, 50, 36, 42, 2, 16, 21, 22, 59, 55, 7, 62, 8] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 51, 58, 51, 54, 58, 18, 18, 23, 23, 51, 51, 23, 58, 26, 51, 0, 57, 51, 37, 43, 35, 49, 53, 54, 57, 53, 37, 61, 40, 58, 57, 0, 58, 60, 58, 58, 24, 61, 60, 58, 61, 61, 60, 40, 51, 51, 58, 0, 54, 58, 18, 18, 54, 54, 58, 54, 54, 58, 58, 54, 37, 60, 54, 0, 44, 32, 32, 53, 54, 61, 54, 37, 60, 44, 58, 43, 58, 58, 44, 0, 10, 58, 61, 58, 58, 58, 43, 58, 40, 18, 35, 58, 18, 32, 10, 0, 18, 23, 18, 58, 54, 3, 58, 10, 18, 49, 24, 18, 32, 58, 18, 0, 17, 18, 58, 54, 23, 60, 24, 23, 53, 61, 54, 53, 61, 23, 17, 0, 23, 61, 53, 23, 61, 25, 23, 54, 60, 54, 54, 58, 18, 18, 23, 0, 58, 54, 23, 54, 26, 51, 57, 58, 58, 61, 58, 58, 58, 61, 58, 0, 51, 51, 58, 58, 51, 53, 61, 54, 54, 58, 54, 54, 53, 54, 51, 0, 23, 54, 61, 23, 37, 61, 54, 37, 43, 3, 23, 23, 23, 51, 23, 0, 54, 11, 58, 61, 60, 58, 60, 58, 58, 60, 61, 54, 58, 54, 54, 0, 60, 26, 40, 40, 58, 44, 40, 10, 24, 25, 26, 58, 61, 11, 60, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
