import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6620 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4051353051 : Nat) + (2619969122 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((4051353051 : Nat) + (2619969122 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((4051353051 : Nat) + (2619969122 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((4051353051 : Nat) + (2619969122 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([48, 38, 60, 24, 37, 41, 4, 10, 58, 51, 1, 7, 21, 13, 30, 47] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 54, 56, 56, 52, 57, 52, 56, 56, 50, 49, 55, 52, 61, 62, 62, 54, 0, 62, 62, 39, 46, 36, 46, 62, 55, 39, 39, 55, 46, 62, 46, 56, 62, 0, 56, 61, 61, 52, 62, 62, 62, 61, 62, 61, 61, 62, 62, 56, 62, 56, 0, 61, 57, 16, 26, 56, 57, 25, 27, 25, 25, 26, 62, 52, 39, 61, 61, 0, 45, 36, 46, 62, 55, 5, 39, 5, 45, 62, 45, 57, 46, 61, 57, 45, 0, 45, 40, 57, 57, 9, 45, 61, 45, 62, 45, 52, 36, 52, 16, 36, 45, 0, 14, 62, 55, 5, 5, 5, 5, 14, 46, 56, 46, 62, 26, 46, 40, 14, 0, 26, 50, 9, 14, 27, 14, 26, 46, 56, 62, 62, 56, 62, 57, 62, 26, 0, 50, 57, 62, 62, 62, 62, 62, 50, 55, 62, 57, 55, 57, 55, 50, 50, 0, 49, 55, 55, 61, 62, 55, 49, 39, 61, 25, 5, 9, 5, 9, 57, 49, 0, 5, 5, 9, 27, 45, 55, 39, 62, 27, 39, 45, 5, 14, 62, 55, 5, 0, 23, 5, 23, 39, 52, 55, 61, 25, 5, 61, 5, 27, 62, 55, 5, 23, 0, 5, 23, 61, 61, 46, 61, 25, 45, 45, 5, 14, 62, 61, 9, 5, 5, 0, 14, 45, 62, 62, 62, 26, 62, 62, 14, 26, 62, 62, 27, 23, 23, 14, 0, 62, 62, 46, 62, 62, 45, 45, 46, 46, 62, 55, 45, 39, 61, 45, 62, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
