import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6554 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1754158969 : Nat) + (3702662954 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1754158969 : Nat) + (3702662954 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1754158969 : Nat) + (3702662954 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1754158969 : Nat) + (3702662954 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([29, 18, 3, 17, 23, 27, 5, 0, 6, 30, 60, 53, 45, 9, 10, 58] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 31, 31, 25, 31, 31, 21, 28, 31, 31, 61, 61, 61, 25, 31, 61, 31, 0, 2, 16, 22, 26, 22, 16, 22, 26, 56, 54, 61, 26, 26, 50, 31, 2, 0, 1, 7, 11, 7, 2, 7, 31, 61, 51, 47, 11, 11, 51, 25, 16, 1, 0, 21, 25, 21, 16, 22, 31, 61, 21, 61, 25, 26, 57, 31, 22, 7, 21, 0, 31, 21, 22, 22, 31, 61, 21, 61, 31, 31, 54, 31, 26, 11, 25, 31, 0, 31, 26, 31, 31, 61, 61, 61, 25, 26, 26, 21, 22, 7, 21, 21, 31, 0, 1, 7, 31, 61, 21, 13, 13, 15, 61, 28, 16, 2, 16, 22, 26, 1, 0, 2, 28, 56, 48, 44, 1, 2, 56, 31, 22, 7, 22, 22, 31, 7, 2, 0, 22, 54, 54, 47, 15, 2, 54, 31, 26, 31, 31, 31, 31, 31, 28, 22, 0, 28, 61, 61, 31, 26, 26, 61, 56, 61, 61, 61, 61, 61, 56, 54, 28, 0, 61, 61, 61, 56, 56, 61, 54, 51, 21, 21, 61, 21, 48, 54, 61, 61, 0, 61, 61, 61, 61, 61, 61, 47, 61, 61, 61, 13, 44, 47, 61, 61, 61, 0, 13, 47, 61, 25, 26, 11, 25, 31, 25, 13, 1, 15, 31, 61, 61, 13, 0, 11, 57, 31, 26, 11, 26, 31, 26, 15, 2, 2, 26, 56, 61, 47, 11, 0, 26, 61, 50, 51, 57, 54, 26, 61, 56, 54, 26, 56, 61, 61, 57, 26, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
