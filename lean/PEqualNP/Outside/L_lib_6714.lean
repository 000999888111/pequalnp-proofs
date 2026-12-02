import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6714 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4061818826 : Nat) + (699290022 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((4061818826 : Nat) + (699290022 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((4061818826 : Nat) + (699290022 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((4061818826 : Nat) + (699290022 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([20, 34, 56, 44, 59, 31, 14, 61, 7, 8, 13, 55, 19, 33] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 54, 60, 60, 63, 23, 22, 60, 23, 24, 21, 54, 23, 52, 54, 0, 58, 42, 58, 63, 42, 63, 38, 42, 47, 54, 35, 35, 60, 58, 0, 60, 58, 63, 62, 60, 63, 24, 60, 63, 58, 57, 60, 42, 60, 0, 63, 63, 12, 60, 47, 12, 45, 63, 63, 45, 63, 58, 58, 63, 0, 63, 63, 63, 63, 58, 63, 63, 27, 57, 23, 63, 63, 63, 63, 0, 15, 63, 23, 27, 15, 63, 27, 63, 22, 42, 62, 12, 63, 15, 0, 63, 15, 12, 15, 63, 27, 47, 60, 63, 60, 60, 63, 63, 63, 0, 63, 60, 45, 63, 63, 57, 23, 38, 63, 47, 63, 23, 15, 63, 0, 15, 15, 23, 23, 35, 24, 42, 24, 12, 58, 27, 12, 60, 15, 0, 12, 63, 27, 41, 21, 47, 60, 45, 63, 15, 15, 45, 15, 12, 0, 63, 27, 45, 54, 54, 63, 63, 63, 63, 63, 63, 23, 63, 63, 0, 23, 35, 23, 35, 58, 63, 27, 27, 27, 63, 23, 27, 27, 23, 0, 35, 52, 35, 57, 45, 57, 63, 47, 57, 35, 41, 45, 35, 35, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
