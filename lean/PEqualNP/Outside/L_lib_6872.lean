import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6872 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1245814631 : Nat) + (701550780 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1245814631 : Nat) + (701550780 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1245814631 : Nat) + (701550780 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1245814631 : Nat) + (701550780 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([56, 61, 16, 30, 6, 34, 59, 5, 12, 36, 46, 15, 10, 25, 39, 54] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 57, 24, 24, 4, 32, 57, 4, 24, 32, 40, 13, 24, 24, 32, 48, 57, 0, 17, 28, 4, 32, 57, 13, 13, 45, 45, 13, 13, 29, 45, 53, 24, 17, 0, 18, 4, 18, 17, 4, 4, 4, 4, 3, 18, 17, 3, 18, 24, 28, 18, 0, 14, 14, 26, 4, 14, 4, 14, 14, 14, 24, 7, 62, 4, 4, 4, 14, 0, 38, 3, 4, 4, 4, 14, 7, 14, 3, 7, 38, 32, 32, 18, 14, 38, 0, 42, 3, 4, 32, 38, 3, 42, 3, 38, 38, 57, 57, 17, 26, 3, 42, 0, 3, 13, 32, 42, 31, 26, 57, 43, 50, 4, 13, 4, 4, 4, 3, 3, 0, 4, 4, 4, 7, 3, 13, 7, 4, 24, 13, 4, 14, 4, 4, 13, 4, 0, 4, 14, 13, 14, 13, 4, 4, 32, 45, 4, 4, 4, 32, 32, 4, 4, 0, 38, 4, 4, 4, 38, 38, 40, 45, 4, 14, 14, 38, 42, 4, 14, 38, 0, 14, 14, 13, 38, 38, 13, 13, 3, 14, 7, 3, 31, 7, 13, 4, 14, 0, 14, 13, 7, 7, 24, 13, 18, 14, 14, 42, 26, 3, 14, 4, 14, 14, 0, 24, 3, 14, 24, 29, 17, 24, 3, 3, 57, 13, 13, 4, 13, 13, 24, 0, 3, 17, 32, 45, 3, 7, 7, 38, 43, 7, 4, 38, 38, 7, 3, 3, 0, 38, 48, 53, 18, 62, 38, 38, 50, 4, 4, 38, 38, 7, 14, 17, 38, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
