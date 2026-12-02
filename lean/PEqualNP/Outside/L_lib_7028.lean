import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7028 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2701059364 : Nat) + (3902678781 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2701059364 : Nat) + (3902678781 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2701059364 : Nat) + (3902678781 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2701059364 : Nat) + (3902678781 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([8, 14, 41, 62, 42, 32, 52, 59, 35, 37, 49, 18, 21, 61] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 12, 40, 60, 40, 40, 60, 58, 43, 44, 57, 26, 28, 60, 12, 0, 47, 46, 46, 46, 60, 58, 47, 47, 60, 30, 30, 60, 40, 47, 0, 60, 43, 40, 60, 57, 43, 33, 57, 58, 57, 57, 60, 46, 60, 0, 58, 60, 60, 58, 58, 60, 60, 58, 60, 60, 40, 46, 43, 58, 0, 40, 60, 58, 43, 47, 58, 58, 60, 60, 40, 46, 40, 60, 40, 0, 48, 58, 33, 33, 48, 48, 53, 60, 60, 60, 60, 60, 60, 48, 0, 60, 54, 53, 53, 54, 53, 60, 58, 58, 57, 58, 58, 58, 60, 0, 43, 57, 57, 58, 57, 57, 43, 47, 43, 58, 43, 33, 54, 43, 0, 33, 33, 3, 53, 57, 44, 47, 33, 60, 47, 33, 53, 57, 33, 0, 53, 54, 53, 53, 57, 60, 57, 60, 58, 48, 53, 57, 33, 53, 0, 48, 53, 57, 26, 30, 58, 58, 58, 48, 54, 58, 3, 54, 48, 0, 16, 60, 28, 30, 57, 60, 60, 53, 53, 57, 53, 53, 53, 16, 0, 53, 60, 60, 57, 60, 60, 60, 60, 57, 57, 53, 57, 60, 53, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
