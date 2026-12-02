import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6510 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3442927995 : Nat) + (1959220364 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3442927995 : Nat) + (1959220364 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3442927995 : Nat) + (1959220364 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3442927995 : Nat) + (1959220364 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([61, 6, 13, 0, 20, 17, 24, 48, 18, 34, 3, 39, 54, 44, 27] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 63, 45, 57, 53, 57, 57, 57, 63, 63, 63, 63, 63, 45, 63, 63, 0, 12, 2, 22, 23, 28, 52, 22, 38, 7, 38, 38, 38, 23, 45, 12, 0, 12, 29, 29, 29, 57, 29, 47, 9, 47, 63, 45, 29, 57, 2, 12, 0, 16, 16, 16, 32, 16, 32, 2, 38, 52, 40, 25, 53, 22, 29, 16, 0, 16, 28, 52, 22, 52, 23, 53, 52, 52, 29, 57, 23, 29, 16, 16, 0, 25, 16, 19, 51, 19, 53, 53, 57, 25, 57, 28, 29, 16, 28, 25, 0, 56, 16, 56, 25, 63, 56, 56, 25, 57, 52, 57, 32, 52, 16, 56, 0, 16, 32, 51, 53, 52, 56, 59, 63, 22, 29, 16, 22, 19, 16, 16, 0, 2, 19, 51, 22, 56, 19, 63, 38, 47, 32, 52, 51, 56, 32, 2, 0, 2, 38, 38, 40, 59, 63, 7, 9, 2, 23, 19, 25, 51, 19, 2, 0, 7, 51, 47, 19, 63, 38, 47, 38, 53, 53, 63, 53, 51, 38, 7, 0, 38, 47, 63, 63, 38, 63, 52, 52, 53, 56, 52, 22, 38, 51, 38, 0, 52, 63, 45, 38, 45, 40, 52, 57, 56, 56, 56, 40, 47, 47, 52, 0, 63, 63, 23, 29, 25, 29, 25, 25, 59, 19, 59, 19, 63, 63, 63, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
