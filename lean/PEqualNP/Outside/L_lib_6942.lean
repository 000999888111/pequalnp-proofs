import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6942 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((503083215 : Nat) + (1770020859 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((503083215 : Nat) + (1770020859 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((503083215 : Nat) + (1770020859 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((503083215 : Nat) + (1770020859 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([61, 13, 62, 56, 59, 21, 28, 55, 26, 0, 14, 42, 35, 36] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 29, 60, 57, 57, 29, 29, 53, 25, 4, 15, 45, 45, 45, 29, 0, 15, 8, 9, 5, 29, 5, 8, 4, 15, 8, 5, 4, 60, 15, 0, 58, 58, 29, 30, 54, 30, 4, 30, 58, 34, 52, 57, 8, 58, 0, 57, 16, 60, 48, 58, 8, 8, 58, 34, 48, 57, 9, 58, 57, 0, 17, 25, 51, 58, 8, 10, 58, 51, 34, 29, 5, 29, 16, 17, 0, 29, 53, 16, 4, 4, 4, 5, 4, 29, 29, 30, 60, 25, 29, 0, 29, 30, 4, 30, 8, 4, 4, 53, 5, 54, 48, 51, 53, 29, 0, 30, 4, 15, 34, 51, 52, 25, 8, 30, 58, 58, 16, 30, 30, 0, 8, 10, 10, 10, 4, 4, 4, 4, 8, 8, 4, 4, 4, 8, 0, 4, 8, 34, 4, 15, 15, 30, 8, 10, 4, 30, 15, 10, 4, 0, 10, 10, 4, 45, 8, 58, 58, 58, 4, 8, 34, 10, 8, 10, 0, 34, 34, 45, 5, 34, 34, 51, 5, 4, 51, 10, 34, 10, 34, 0, 34, 45, 4, 52, 48, 34, 4, 4, 52, 4, 4, 4, 34, 34, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
