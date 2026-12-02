import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7188 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2042482122 : Nat) + (1388237653 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2042482122 : Nat) + (1388237653 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2042482122 : Nat) + (1388237653 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2042482122 : Nat) + (1388237653 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([1, 27, 41, 8, 16, 29, 50, 49, 23, 32, 52, 6, 47, 62] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 25, 33, 9, 17, 25, 48, 33, 17, 33, 48, 5, 45, 63, 25, 0, 59, 26, 26, 31, 59, 59, 31, 59, 63, 31, 63, 63, 33, 59, 0, 9, 56, 61, 59, 33, 63, 33, 61, 45, 45, 63, 9, 26, 9, 0, 0, 25, 58, 56, 31, 0, 56, 12, 45, 58, 17, 26, 56, 0, 0, 25, 48, 48, 22, 48, 48, 22, 63, 58, 25, 31, 61, 25, 25, 0, 63, 61, 31, 61, 61, 31, 63, 63, 48, 59, 59, 58, 48, 63, 0, 48, 54, 48, 54, 54, 63, 58, 33, 59, 33, 56, 48, 61, 48, 0, 17, 48, 48, 54, 63, 63, 17, 31, 63, 31, 22, 31, 54, 17, 0, 54, 54, 22, 63, 63, 33, 59, 33, 0, 48, 61, 48, 48, 54, 0, 48, 4, 45, 58, 48, 63, 61, 56, 48, 61, 54, 48, 54, 48, 0, 54, 63, 54, 5, 31, 45, 12, 22, 31, 54, 54, 22, 4, 54, 0, 39, 54, 45, 63, 45, 45, 63, 63, 63, 63, 63, 45, 63, 39, 0, 63, 63, 63, 63, 58, 58, 63, 58, 63, 63, 58, 54, 54, 63, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
