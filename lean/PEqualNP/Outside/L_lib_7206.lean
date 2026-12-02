import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7206 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3278511347 : Nat) + (3647109345 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3278511347 : Nat) + (3647109345 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3278511347 : Nat) + (3647109345 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3278511347 : Nat) + (3647109345 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([10, 19, 25, 32, 43, 56, 12, 45, 1, 49, 39, 46, 22, 63] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 27, 27, 42, 42, 58, 14, 47, 9, 58, 47, 42, 26, 58, 27, 0, 27, 51, 51, 58, 29, 61, 3, 51, 55, 58, 23, 55, 27, 27, 0, 57, 57, 57, 29, 61, 9, 57, 61, 61, 29, 61, 42, 51, 57, 0, 42, 48, 40, 41, 33, 48, 36, 42, 52, 61, 42, 51, 57, 42, 0, 58, 47, 47, 41, 57, 47, 47, 58, 47, 58, 58, 57, 48, 58, 0, 40, 61, 57, 57, 61, 58, 58, 61, 14, 29, 29, 40, 47, 40, 0, 13, 13, 61, 47, 14, 28, 61, 47, 61, 61, 41, 47, 61, 13, 0, 41, 61, 47, 47, 61, 61, 9, 3, 9, 33, 41, 57, 13, 41, 0, 33, 35, 47, 23, 61, 58, 51, 57, 48, 57, 57, 61, 61, 33, 0, 55, 61, 55, 61, 47, 55, 61, 36, 47, 61, 47, 47, 35, 55, 0, 47, 55, 55, 42, 58, 61, 42, 47, 58, 14, 47, 47, 61, 47, 0, 14, 47, 26, 23, 29, 52, 58, 58, 28, 61, 23, 55, 55, 14, 0, 55, 58, 55, 61, 61, 47, 61, 61, 61, 61, 61, 55, 47, 55, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
