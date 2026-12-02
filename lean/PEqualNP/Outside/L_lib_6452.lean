import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6452 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1022556899 : Nat) + (3063081053 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1022556899 : Nat) + (3063081053 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1022556899 : Nat) + (3063081053 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1022556899 : Nat) + (3063081053 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([58, 27, 0, 35, 36, 55, 57, 17, 9, 45, 12, 46, 60, 22] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 59, 56, 59, 62, 62, 59, 59, 59, 62, 62, 62, 62, 62, 59, 0, 25, 59, 62, 59, 59, 25, 25, 59, 31, 62, 62, 31, 56, 25, 0, 33, 4, 54, 56, 16, 8, 44, 8, 44, 56, 18, 59, 59, 33, 0, 39, 51, 59, 51, 41, 41, 44, 42, 62, 54, 62, 62, 4, 39, 0, 54, 56, 53, 44, 44, 44, 44, 44, 54, 62, 59, 54, 51, 54, 0, 59, 53, 59, 53, 62, 62, 62, 54, 59, 59, 56, 59, 56, 59, 0, 25, 41, 41, 56, 62, 56, 62, 59, 25, 16, 51, 53, 53, 25, 0, 25, 53, 25, 62, 56, 19, 59, 25, 8, 41, 44, 59, 41, 25, 0, 41, 8, 44, 56, 31, 62, 59, 44, 41, 44, 53, 41, 53, 41, 0, 44, 44, 44, 62, 62, 31, 8, 44, 44, 62, 56, 25, 8, 44, 0, 44, 44, 30, 62, 62, 44, 42, 44, 62, 62, 62, 44, 44, 44, 0, 62, 62, 62, 62, 56, 62, 44, 62, 56, 56, 56, 44, 44, 62, 0, 62, 62, 31, 18, 54, 54, 54, 62, 19, 31, 62, 30, 62, 62, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
