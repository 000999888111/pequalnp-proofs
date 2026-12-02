import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6980 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3835505601 : Nat) + (2071096025 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3835505601 : Nat) + (2071096025 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3835505601 : Nat) + (2071096025 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3835505601 : Nat) + (2071096025 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([8, 32, 11, 35, 59, 6, 16, 19, 26, 31, 45, 49, 56, 52, 46] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 40, 10, 42, 58, 14, 24, 27, 24, 28, 44, 48, 40, 48, 44, 40, 0, 42, 34, 58, 34, 48, 51, 58, 63, 44, 48, 48, 48, 44, 10, 42, 0, 3, 27, 15, 27, 27, 27, 27, 47, 51, 58, 63, 47, 42, 34, 3, 0, 51, 34, 51, 51, 58, 63, 47, 51, 58, 55, 47, 58, 58, 27, 51, 0, 63, 58, 51, 58, 63, 63, 51, 58, 63, 63, 14, 34, 15, 34, 63, 0, 22, 22, 22, 22, 47, 55, 58, 22, 14, 24, 48, 27, 51, 58, 22, 0, 17, 24, 28, 48, 48, 48, 48, 58, 27, 51, 27, 51, 51, 22, 17, 0, 27, 27, 63, 51, 58, 55, 63, 24, 58, 27, 58, 58, 22, 24, 27, 0, 27, 63, 58, 58, 58, 58, 28, 63, 27, 63, 63, 22, 28, 27, 27, 0, 63, 63, 63, 63, 63, 44, 44, 47, 47, 63, 47, 48, 63, 63, 63, 0, 37, 44, 44, 47, 48, 48, 51, 51, 51, 55, 48, 51, 58, 63, 37, 0, 48, 48, 63, 40, 48, 58, 58, 58, 58, 48, 58, 58, 63, 44, 48, 0, 48, 58, 48, 48, 63, 55, 63, 22, 48, 55, 58, 63, 44, 48, 48, 0, 44, 44, 44, 47, 47, 63, 14, 58, 63, 58, 63, 47, 63, 58, 44, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
