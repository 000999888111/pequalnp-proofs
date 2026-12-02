import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7100 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4115782610 : Nat) + (1955507422 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((4115782610 : Nat) + (1955507422 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((4115782610 : Nat) + (1955507422 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((4115782610 : Nat) + (1955507422 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([1, 45, 11, 49, 55, 7, 36, 8, 16, 22, 31, 60, 26, 34] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 5, 3, 17, 3, 3, 0, 0, 0, 0, 3, 0, 0, 0, 5, 0, 13, 37, 37, 5, 37, 13, 0, 5, 13, 44, 10, 32, 3, 13, 0, 3, 3, 3, 0, 10, 0, 2, 27, 10, 10, 2, 17, 37, 3, 0, 53, 3, 32, 0, 17, 17, 17, 48, 17, 32, 3, 37, 3, 53, 0, 23, 37, 0, 17, 23, 23, 52, 18, 54, 3, 5, 3, 3, 23, 0, 5, 0, 0, 23, 23, 5, 2, 2, 0, 37, 0, 32, 37, 5, 0, 0, 0, 52, 5, 44, 0, 32, 0, 13, 10, 0, 0, 0, 0, 0, 0, 0, 10, 40, 10, 0, 0, 0, 0, 17, 17, 0, 0, 0, 0, 18, 17, 48, 18, 0, 0, 5, 2, 17, 23, 23, 52, 0, 18, 0, 23, 52, 18, 2, 3, 13, 27, 17, 23, 23, 5, 10, 17, 23, 0, 63, 27, 2, 0, 44, 10, 48, 52, 5, 44, 40, 48, 52, 63, 0, 56, 32, 0, 10, 10, 17, 18, 2, 0, 10, 18, 18, 27, 56, 0, 2, 0, 32, 2, 32, 54, 2, 32, 0, 0, 2, 2, 32, 2, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
