import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6466 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1268860557 : Nat) + (2835675535 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1268860557 : Nat) + (2835675535 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1268860557 : Nat) + (2835675535 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1268860557 : Nat) + (2835675535 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([9, 21, 27, 30, 10, 50, 0, 33, 24, 40, 3, 43, 61, 46] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 29, 11, 31, 11, 58, 8, 41, 8, 41, 11, 41, 57, 42, 29, 0, 31, 31, 31, 55, 20, 53, 29, 60, 19, 57, 53, 62, 11, 31, 0, 31, 26, 58, 26, 57, 26, 58, 19, 11, 57, 62, 31, 31, 31, 0, 26, 62, 28, 62, 28, 62, 31, 62, 62, 62, 11, 31, 26, 26, 0, 58, 8, 42, 26, 42, 11, 42, 62, 42, 58, 55, 58, 62, 58, 0, 48, 51, 58, 58, 51, 58, 62, 62, 8, 20, 26, 28, 8, 48, 0, 1, 8, 8, 1, 42, 60, 42, 41, 53, 57, 62, 42, 51, 1, 0, 57, 41, 1, 41, 57, 42, 8, 29, 26, 28, 26, 58, 8, 57, 0, 8, 26, 58, 60, 62, 41, 60, 58, 62, 42, 58, 8, 41, 8, 0, 42, 42, 60, 42, 11, 19, 19, 31, 11, 51, 1, 1, 26, 42, 0, 11, 57, 42, 41, 57, 11, 62, 42, 58, 42, 41, 58, 42, 11, 0, 57, 42, 57, 53, 57, 62, 62, 62, 60, 57, 60, 60, 57, 57, 0, 62, 42, 62, 62, 62, 42, 62, 42, 42, 62, 42, 42, 42, 62, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
