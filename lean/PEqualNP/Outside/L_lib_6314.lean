import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6314 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3658771480 : Nat) + (2205133761 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3658771480 : Nat) + (2205133761 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3658771480 : Nat) + (2205133761 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3658771480 : Nat) + (2205133761 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([3, 4, 10, 13, 18, 28, 53, 51, 54, 39, 43, 63, 27, 32, 57] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 7, 2, 15, 19, 29, 55, 35, 55, 35, 35, 59, 19, 35, 59, 7, 0, 12, 12, 22, 12, 52, 55, 52, 37, 46, 62, 29, 36, 61, 2, 12, 0, 15, 26, 26, 62, 59, 62, 46, 42, 62, 26, 42, 59, 15, 12, 15, 0, 29, 29, 61, 61, 62, 37, 15, 61, 29, 44, 61, 19, 22, 26, 29, 0, 26, 55, 19, 22, 55, 59, 62, 26, 34, 59, 29, 12, 26, 29, 26, 0, 61, 62, 62, 62, 62, 62, 29, 60, 61, 55, 52, 62, 61, 55, 61, 0, 55, 55, 55, 61, 61, 61, 52, 61, 35, 55, 59, 61, 19, 62, 55, 0, 55, 55, 59, 59, 59, 35, 59, 55, 52, 62, 62, 22, 62, 55, 55, 0, 55, 62, 62, 62, 52, 62, 35, 37, 46, 37, 55, 62, 55, 55, 55, 0, 35, 55, 59, 37, 61, 35, 46, 42, 15, 59, 62, 61, 59, 62, 35, 0, 59, 59, 42, 59, 59, 62, 62, 61, 62, 62, 61, 59, 62, 55, 59, 0, 59, 62, 61, 19, 29, 26, 29, 26, 29, 61, 59, 62, 59, 59, 59, 0, 59, 59, 35, 36, 42, 44, 34, 60, 52, 35, 52, 37, 42, 62, 59, 0, 33, 59, 61, 59, 61, 59, 61, 61, 59, 62, 61, 59, 61, 59, 33, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
