import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6386 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1267617661 : Nat) + (4190279758 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1267617661 : Nat) + (4190279758 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1267617661 : Nat) + (4190279758 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1267617661 : Nat) + (4190279758 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([5, 44, 56, 23, 18, 30, 61, 54, 33, 34, 0, 47, 17, 9] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 45, 57, 21, 22, 31, 53, 53, 37, 39, 1, 45, 21, 13, 45, 0, 40, 53, 58, 46, 45, 52, 45, 46, 40, 46, 57, 45, 57, 40, 0, 58, 58, 58, 57, 58, 57, 58, 48, 58, 57, 57, 21, 53, 58, 0, 22, 31, 53, 22, 53, 51, 22, 39, 21, 31, 22, 58, 58, 22, 0, 26, 58, 50, 51, 50, 16, 58, 16, 26, 31, 46, 58, 31, 26, 0, 31, 22, 58, 58, 28, 46, 31, 31, 53, 45, 57, 53, 58, 31, 0, 53, 57, 58, 57, 45, 57, 57, 53, 52, 58, 22, 50, 22, 53, 0, 53, 50, 52, 46, 53, 58, 37, 45, 57, 53, 51, 58, 57, 53, 0, 32, 32, 45, 1, 41, 39, 46, 58, 51, 50, 58, 58, 50, 32, 0, 32, 46, 51, 42, 1, 40, 48, 22, 16, 28, 57, 52, 32, 32, 0, 46, 16, 1, 45, 46, 58, 39, 58, 46, 45, 46, 45, 46, 46, 0, 57, 45, 21, 57, 57, 21, 16, 31, 57, 53, 1, 51, 16, 57, 0, 1, 13, 45, 57, 31, 26, 31, 57, 58, 41, 42, 1, 45, 1, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
