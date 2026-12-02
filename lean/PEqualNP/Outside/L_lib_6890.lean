import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6890 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((311257706 : Nat) + (3924724434 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((311257706 : Nat) + (3924724434 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((311257706 : Nat) + (3924724434 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((311257706 : Nat) + (3924724434 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([59, 50, 41, 39, 49, 3, 62, 61, 23, 13, 36, 25, 16, 6, 56, 28] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 58, 57, 35, 57, 35, 58, 57, 31, 57, 60, 57, 58, 58, 58, 60, 58, 0, 58, 35, 48, 35, 58, 60, 22, 60, 52, 58, 48, 34, 58, 60, 57, 58, 0, 45, 57, 35, 60, 57, 57, 45, 45, 57, 57, 46, 57, 60, 35, 35, 45, 0, 37, 35, 46, 45, 7, 45, 37, 57, 52, 7, 60, 60, 57, 48, 57, 37, 0, 35, 60, 57, 21, 57, 52, 57, 48, 52, 57, 60, 35, 35, 35, 35, 35, 0, 58, 57, 7, 15, 37, 27, 17, 7, 58, 31, 58, 58, 60, 46, 60, 58, 0, 60, 31, 60, 60, 60, 60, 46, 60, 60, 57, 60, 57, 45, 57, 57, 60, 0, 31, 45, 60, 57, 60, 60, 60, 60, 31, 22, 57, 7, 21, 7, 31, 31, 0, 31, 52, 31, 22, 22, 60, 31, 57, 60, 45, 45, 57, 15, 60, 45, 31, 0, 45, 29, 29, 15, 60, 29, 60, 52, 45, 37, 52, 37, 60, 60, 52, 45, 0, 60, 52, 4, 60, 60, 57, 58, 57, 57, 57, 27, 60, 57, 31, 29, 60, 0, 24, 31, 57, 29, 58, 48, 57, 52, 48, 17, 60, 60, 22, 29, 52, 24, 0, 22, 48, 24, 58, 34, 46, 7, 52, 7, 46, 60, 22, 15, 4, 31, 22, 0, 60, 30, 58, 58, 57, 60, 57, 58, 60, 60, 60, 60, 60, 57, 48, 60, 0, 60, 60, 60, 60, 60, 60, 31, 60, 60, 31, 29, 60, 29, 24, 30, 60, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
