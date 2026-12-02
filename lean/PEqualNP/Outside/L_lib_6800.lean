import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6800 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1763105602 : Nat) + (1943919579 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1763105602 : Nat) + (1943919579 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1763105602 : Nat) + (1943919579 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1763105602 : Nat) + (1943919579 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([17, 18, 20, 27, 29, 6, 30, 15, 12, 24, 9, 57, 32, 35, 54] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 19, 21, 25, 25, 23, 31, 31, 28, 25, 25, 49, 49, 49, 53, 19, 0, 22, 26, 31, 22, 26, 31, 28, 26, 26, 59, 34, 34, 22, 21, 22, 0, 31, 28, 22, 28, 31, 28, 28, 28, 53, 16, 53, 22, 25, 26, 31, 0, 31, 31, 31, 31, 31, 26, 25, 59, 59, 59, 63, 25, 31, 28, 31, 0, 31, 31, 31, 28, 28, 25, 25, 53, 63, 63, 23, 22, 22, 31, 31, 0, 22, 7, 4, 28, 13, 63, 34, 34, 22, 31, 26, 28, 31, 31, 22, 0, 31, 28, 28, 31, 63, 58, 63, 22, 31, 31, 31, 31, 31, 7, 31, 0, 13, 31, 13, 63, 45, 7, 63, 28, 28, 28, 31, 28, 4, 28, 13, 0, 28, 13, 45, 4, 45, 28, 25, 26, 28, 26, 28, 28, 28, 31, 28, 0, 25, 25, 16, 59, 58, 25, 26, 28, 25, 25, 13, 31, 13, 13, 25, 0, 25, 0, 3, 63, 49, 59, 53, 59, 25, 63, 63, 63, 45, 25, 25, 0, 49, 59, 63, 49, 34, 16, 59, 53, 34, 58, 45, 4, 16, 0, 49, 0, 34, 34, 49, 34, 53, 59, 63, 34, 63, 7, 45, 59, 3, 59, 34, 0, 34, 53, 22, 22, 63, 63, 22, 22, 63, 28, 58, 63, 63, 34, 34, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
