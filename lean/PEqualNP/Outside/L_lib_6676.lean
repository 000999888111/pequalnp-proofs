import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6676 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2549282845 : Nat) + (2873731372 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2549282845 : Nat) + (2873731372 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2549282845 : Nat) + (2873731372 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2549282845 : Nat) + (2873731372 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([26, 37, 40, 48, 54, 0, 25, 21, 28, 34, 14, 11, 51, 61, 31] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 62, 58, 58, 62, 18, 27, 30, 30, 58, 30, 27, 58, 62, 30, 62, 0, 44, 53, 55, 36, 53, 53, 60, 39, 46, 41, 55, 53, 55, 58, 44, 0, 32, 62, 32, 41, 60, 60, 42, 46, 42, 58, 60, 62, 58, 53, 32, 0, 52, 32, 49, 53, 60, 50, 62, 58, 50, 60, 62, 62, 55, 62, 52, 0, 52, 62, 55, 62, 50, 62, 62, 55, 62, 62, 18, 36, 32, 32, 52, 0, 16, 16, 16, 32, 10, 10, 50, 60, 30, 27, 53, 41, 49, 62, 16, 0, 29, 29, 58, 30, 27, 49, 29, 29, 30, 53, 60, 53, 55, 16, 29, 0, 29, 55, 30, 29, 55, 53, 29, 30, 60, 60, 60, 62, 16, 29, 29, 0, 62, 30, 30, 62, 60, 30, 58, 39, 42, 50, 50, 32, 58, 55, 62, 0, 46, 42, 50, 62, 62, 30, 46, 46, 62, 62, 10, 30, 30, 30, 46, 0, 10, 62, 62, 30, 27, 41, 42, 58, 62, 10, 27, 29, 30, 42, 10, 0, 27, 41, 27, 58, 55, 58, 50, 55, 50, 49, 55, 62, 50, 62, 27, 0, 55, 55, 62, 53, 60, 60, 62, 60, 29, 53, 60, 62, 62, 41, 55, 0, 29, 30, 55, 62, 62, 62, 30, 29, 29, 30, 62, 30, 27, 55, 29, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
