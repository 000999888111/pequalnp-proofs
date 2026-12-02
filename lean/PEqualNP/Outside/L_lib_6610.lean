import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6610 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1172545383 : Nat) + (1475764319 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1172545383 : Nat) + (1475764319 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1172545383 : Nat) + (1475764319 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1172545383 : Nat) + (1475764319 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([45, 12, 15, 57, 5, 9, 16, 26, 46, 50, 60, 36, 33, 2, 53, 22] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 44, 47, 61, 37, 41, 61, 63, 47, 63, 61, 44, 41, 47, 61, 63, 44, 0, 14, 61, 13, 13, 28, 28, 44, 48, 44, 44, 44, 14, 61, 28, 47, 14, 0, 63, 13, 13, 31, 31, 47, 63, 63, 47, 47, 14, 63, 31, 61, 61, 63, 0, 61, 41, 48, 59, 63, 59, 61, 61, 41, 59, 61, 63, 37, 13, 13, 61, 0, 13, 20, 31, 47, 51, 61, 37, 37, 7, 37, 20, 41, 13, 13, 41, 13, 0, 25, 27, 47, 59, 61, 44, 41, 3, 61, 31, 61, 28, 31, 48, 20, 25, 0, 18, 48, 48, 48, 48, 48, 18, 48, 20, 63, 28, 31, 59, 31, 27, 18, 0, 42, 18, 28, 48, 59, 18, 63, 18, 47, 44, 47, 63, 47, 47, 48, 42, 0, 42, 44, 44, 47, 42, 63, 14, 63, 48, 63, 59, 51, 59, 48, 18, 42, 0, 48, 48, 51, 18, 51, 18, 61, 44, 63, 61, 61, 61, 48, 28, 44, 48, 0, 44, 61, 48, 61, 28, 44, 44, 47, 61, 37, 44, 48, 48, 44, 48, 44, 0, 37, 4, 37, 20, 41, 44, 47, 41, 37, 41, 48, 59, 47, 51, 61, 37, 0, 3, 37, 51, 47, 14, 14, 59, 7, 3, 18, 18, 42, 18, 48, 4, 3, 0, 51, 18, 61, 61, 63, 61, 37, 61, 48, 63, 63, 51, 61, 37, 37, 51, 0, 20, 63, 28, 31, 63, 20, 31, 20, 18, 14, 18, 28, 20, 51, 18, 20, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
