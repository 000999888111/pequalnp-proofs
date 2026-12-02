import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6540 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1379761356 : Nat) + (989371375 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1379761356 : Nat) + (989371375 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1379761356 : Nat) + (989371375 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1379761356 : Nat) + (989371375 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([13, 25, 16, 21, 61, 30, 44, 47, 37, 54, 32, 59, 19, 11, 6] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 29, 29, 29, 45, 31, 45, 45, 45, 63, 45, 63, 31, 15, 15, 29, 0, 24, 29, 29, 31, 56, 63, 49, 63, 56, 27, 27, 27, 31, 29, 24, 0, 17, 56, 26, 56, 63, 49, 50, 48, 58, 17, 27, 22, 29, 29, 17, 0, 29, 31, 45, 63, 5, 23, 49, 63, 23, 31, 23, 45, 29, 56, 29, 0, 63, 45, 63, 45, 63, 56, 63, 63, 63, 63, 31, 31, 26, 31, 63, 0, 62, 63, 63, 62, 62, 63, 31, 31, 22, 45, 56, 56, 45, 45, 62, 0, 46, 45, 62, 36, 63, 63, 46, 46, 45, 63, 63, 63, 63, 63, 46, 0, 45, 63, 46, 63, 63, 15, 46, 45, 49, 49, 5, 45, 63, 45, 45, 0, 36, 36, 63, 49, 45, 36, 63, 63, 50, 23, 63, 62, 62, 63, 36, 0, 50, 63, 50, 63, 22, 45, 56, 48, 49, 56, 62, 36, 46, 36, 50, 0, 58, 50, 42, 36, 63, 27, 58, 63, 63, 63, 63, 63, 63, 63, 58, 0, 27, 27, 63, 31, 27, 17, 23, 63, 31, 63, 63, 49, 50, 50, 27, 0, 27, 23, 15, 27, 27, 31, 63, 31, 46, 15, 45, 63, 42, 27, 27, 0, 15, 15, 31, 22, 23, 63, 22, 46, 46, 36, 22, 36, 63, 23, 15, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
