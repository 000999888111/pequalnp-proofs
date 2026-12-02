import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6434 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3895130755 : Nat) + (3067046255 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3895130755 : Nat) + (3067046255 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3895130755 : Nat) + (3067046255 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3895130755 : Nat) + (3067046255 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 17 (fun j i => Nat.testBit (([7, 40, 58, 60, 57, 0, 37, 9, 12, 43, 46, 30, 27, 48, 17, 29, 54] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 47, 62, 62, 59, 6, 39, 5, 6, 47, 47, 23, 23, 53, 23, 23, 39, 47, 0, 56, 56, 56, 8, 44, 41, 44, 42, 44, 62, 59, 56, 56, 56, 62, 62, 56, 0, 62, 59, 56, 62, 59, 62, 59, 62, 62, 59, 56, 59, 62, 62, 62, 56, 62, 0, 56, 56, 53, 56, 44, 62, 62, 62, 62, 56, 56, 28, 62, 59, 56, 59, 56, 0, 56, 53, 41, 56, 59, 62, 62, 59, 56, 25, 25, 62, 6, 8, 56, 56, 56, 0, 36, 8, 8, 42, 44, 28, 26, 16, 16, 28, 52, 39, 44, 62, 53, 53, 36, 0, 41, 44, 47, 47, 62, 59, 53, 53, 53, 53, 5, 41, 59, 56, 41, 8, 41, 0, 8, 41, 47, 28, 25, 56, 25, 25, 62, 6, 44, 62, 44, 56, 8, 44, 8, 0, 47, 44, 28, 28, 56, 28, 28, 62, 47, 42, 59, 62, 59, 42, 47, 41, 47, 0, 47, 62, 59, 59, 59, 59, 62, 47, 44, 62, 62, 62, 44, 47, 47, 44, 47, 0, 62, 62, 62, 62, 62, 62, 23, 62, 62, 62, 62, 28, 62, 28, 28, 62, 62, 0, 26, 62, 28, 28, 62, 23, 59, 59, 62, 59, 26, 59, 25, 28, 59, 62, 26, 0, 59, 25, 25, 62, 53, 56, 56, 56, 56, 16, 53, 56, 56, 59, 62, 62, 59, 0, 16, 56, 52, 23, 56, 59, 56, 25, 16, 53, 25, 28, 59, 62, 28, 25, 16, 0, 25, 53, 23, 56, 62, 28, 25, 28, 53, 25, 28, 59, 62, 28, 25, 56, 25, 0, 62, 39, 62, 62, 62, 62, 52, 53, 62, 62, 62, 62, 62, 62, 52, 53, 62, 0] : List Nat).getD (j.val * 17 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
