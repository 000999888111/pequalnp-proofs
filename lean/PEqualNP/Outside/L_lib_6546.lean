import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6546 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1051184591 : Nat) + (3969529414 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1051184591 : Nat) + (3969529414 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1051184591 : Nat) + (3969529414 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1051184591 : Nat) + (3969529414 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([52, 28, 44, 41, 61, 62, 51, 23, 25, 38, 8, 42, 18, 1, 11] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 60, 60, 60, 60, 60, 54, 54, 60, 54, 60, 60, 54, 53, 60, 60, 0, 60, 60, 60, 60, 60, 31, 24, 60, 24, 60, 30, 24, 31, 60, 60, 0, 40, 60, 60, 60, 60, 60, 46, 40, 46, 60, 40, 47, 60, 60, 40, 0, 57, 60, 57, 57, 57, 47, 40, 43, 57, 9, 43, 60, 60, 60, 57, 0, 60, 57, 53, 57, 60, 60, 60, 60, 57, 57, 60, 60, 60, 60, 60, 0, 54, 54, 60, 54, 60, 46, 54, 60, 47, 54, 60, 60, 57, 57, 54, 0, 19, 57, 54, 57, 50, 50, 35, 43, 54, 31, 60, 57, 53, 54, 19, 0, 31, 54, 31, 54, 22, 19, 31, 60, 24, 60, 57, 57, 60, 57, 31, 0, 60, 24, 57, 24, 9, 9, 54, 60, 46, 47, 60, 54, 54, 54, 60, 0, 46, 46, 54, 39, 47, 60, 24, 40, 40, 60, 60, 57, 31, 24, 46, 0, 40, 24, 9, 9, 60, 60, 46, 43, 60, 46, 50, 54, 57, 46, 40, 0, 50, 43, 43, 54, 30, 60, 57, 60, 54, 50, 22, 24, 54, 24, 50, 0, 19, 19, 53, 24, 40, 9, 57, 60, 35, 19, 9, 39, 9, 43, 19, 0, 9, 60, 31, 47, 43, 57, 47, 43, 31, 9, 47, 9, 43, 19, 9, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
