import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6724 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2380921106 : Nat) + (62607821 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2380921106 : Nat) + (62607821 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2380921106 : Nat) + (62607821 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2380921106 : Nat) + (62607821 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([1, 4, 22, 13, 11, 26, 16, 57, 52, 21, 19, 32, 8, 46, 35] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 5, 20, 9, 9, 25, 17, 41, 37, 17, 17, 33, 9, 47, 33, 5, 0, 20, 5, 10, 30, 20, 61, 36, 20, 20, 36, 0, 36, 37, 20, 20, 0, 30, 30, 30, 20, 63, 54, 20, 18, 54, 30, 62, 54, 9, 5, 30, 0, 9, 30, 29, 61, 61, 29, 29, 45, 9, 47, 47, 9, 10, 30, 9, 0, 10, 25, 59, 63, 29, 3, 43, 10, 47, 43, 25, 30, 30, 30, 10, 0, 18, 59, 62, 30, 18, 58, 10, 62, 59, 17, 20, 20, 29, 25, 18, 0, 25, 20, 20, 18, 0, 0, 62, 50, 41, 61, 63, 61, 59, 59, 25, 0, 61, 61, 59, 41, 41, 63, 59, 37, 36, 54, 61, 63, 62, 20, 61, 0, 20, 54, 36, 60, 62, 54, 17, 20, 20, 29, 29, 30, 20, 61, 20, 0, 17, 37, 29, 63, 37, 17, 20, 18, 29, 3, 18, 18, 59, 54, 17, 0, 50, 25, 63, 3, 33, 36, 54, 45, 43, 58, 0, 41, 36, 37, 50, 0, 0, 42, 33, 9, 0, 30, 9, 10, 10, 0, 41, 60, 29, 25, 0, 0, 42, 43, 47, 36, 62, 47, 47, 62, 62, 63, 62, 63, 63, 42, 42, 0, 47, 33, 37, 54, 47, 43, 59, 50, 59, 54, 37, 3, 33, 43, 47, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
