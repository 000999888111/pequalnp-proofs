import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6596 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2272433964 : Nat) + (2406337099 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2272433964 : Nat) + (2406337099 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2272433964 : Nat) + (2406337099 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2272433964 : Nat) + (2406337099 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([5, 53, 12, 17, 20, 2, 46, 54, 15, 48, 26, 9, 33, 59] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 37, 13, 1, 4, 7, 45, 55, 13, 52, 30, 13, 37, 61, 37, 0, 61, 49, 52, 55, 62, 55, 61, 52, 62, 61, 49, 61, 13, 61, 0, 29, 28, 14, 44, 62, 14, 60, 30, 13, 45, 62, 1, 49, 29, 0, 16, 19, 62, 55, 29, 49, 27, 1, 49, 49, 4, 52, 28, 16, 0, 18, 62, 52, 30, 52, 30, 29, 52, 62, 7, 55, 14, 19, 18, 0, 42, 34, 14, 34, 18, 11, 34, 42, 45, 62, 44, 62, 62, 42, 0, 62, 14, 62, 62, 45, 45, 62, 55, 55, 62, 55, 52, 34, 62, 0, 62, 52, 62, 62, 55, 62, 13, 61, 14, 29, 30, 14, 14, 62, 0, 62, 30, 13, 45, 27, 52, 52, 60, 49, 52, 34, 62, 52, 62, 0, 18, 49, 49, 49, 30, 62, 30, 27, 30, 18, 62, 62, 30, 18, 0, 27, 49, 27, 13, 61, 13, 1, 29, 11, 45, 62, 13, 49, 27, 0, 1, 27, 37, 49, 45, 49, 52, 34, 45, 55, 45, 49, 49, 1, 0, 49, 61, 61, 62, 49, 62, 42, 62, 62, 27, 49, 27, 27, 49, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
