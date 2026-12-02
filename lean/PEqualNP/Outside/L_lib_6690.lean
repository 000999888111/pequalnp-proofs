import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6690 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3032216284 : Nat) + (1541905282 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3032216284 : Nat) + (1541905282 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3032216284 : Nat) + (1541905282 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3032216284 : Nat) + (1541905282 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([26, 9, 33, 59, 50, 62, 40, 2, 47, 14, 16, 19, 53, 28, 31] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 27, 58, 58, 58, 58, 58, 18, 63, 30, 24, 27, 63, 30, 30, 27, 0, 1, 27, 58, 63, 8, 11, 45, 11, 25, 27, 61, 25, 27, 58, 1, 0, 51, 51, 63, 32, 35, 45, 46, 32, 51, 37, 61, 63, 58, 27, 51, 0, 58, 63, 58, 58, 63, 63, 58, 51, 63, 63, 63, 58, 58, 51, 58, 0, 58, 58, 34, 63, 58, 18, 51, 52, 58, 63, 58, 63, 63, 63, 58, 0, 58, 58, 63, 46, 58, 63, 63, 30, 63, 58, 8, 32, 58, 58, 58, 0, 42, 46, 46, 32, 58, 61, 24, 63, 18, 11, 35, 58, 34, 58, 42, 0, 46, 10, 18, 18, 52, 30, 30, 63, 45, 45, 63, 63, 63, 46, 46, 0, 46, 63, 63, 63, 63, 63, 30, 11, 46, 63, 58, 46, 46, 10, 46, 0, 30, 30, 63, 30, 30, 24, 25, 32, 58, 18, 58, 32, 18, 63, 30, 0, 18, 52, 24, 30, 27, 27, 51, 51, 51, 63, 58, 18, 63, 30, 18, 0, 51, 30, 27, 63, 61, 37, 63, 52, 63, 61, 52, 63, 63, 52, 51, 0, 61, 63, 30, 25, 61, 63, 58, 30, 24, 30, 63, 30, 24, 30, 61, 0, 30, 30, 27, 63, 63, 63, 63, 63, 30, 63, 30, 30, 27, 63, 30, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
