import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6828 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2293604222 : Nat) + (3601068773 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2293604222 : Nat) + (3601068773 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2293604222 : Nat) + (3601068773 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2293604222 : Nat) + (3601068773 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([58, 18, 32, 6, 12, 60, 20, 49, 41, 1, 10, 27, 23, 37] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 26, 40, 14, 14, 56, 22, 50, 40, 0, 26, 26, 19, 33, 26, 0, 0, 22, 0, 22, 22, 17, 0, 0, 26, 19, 19, 0, 40, 0, 0, 0, 0, 36, 0, 33, 33, 0, 0, 0, 0, 33, 14, 22, 0, 0, 14, 14, 22, 0, 0, 0, 14, 7, 7, 7, 14, 0, 0, 14, 0, 28, 28, 0, 13, 0, 14, 13, 7, 13, 56, 22, 36, 14, 28, 0, 28, 52, 40, 0, 14, 24, 22, 36, 22, 22, 0, 22, 28, 28, 0, 17, 0, 0, 0, 17, 22, 36, 50, 17, 33, 0, 0, 52, 17, 0, 33, 17, 0, 17, 17, 33, 40, 0, 33, 0, 13, 40, 0, 33, 0, 33, 40, 25, 7, 33, 0, 0, 0, 0, 0, 0, 0, 17, 33, 0, 0, 17, 7, 33, 26, 26, 0, 14, 14, 14, 0, 0, 40, 0, 0, 26, 7, 0, 26, 19, 0, 7, 13, 24, 17, 17, 25, 17, 26, 0, 19, 7, 19, 19, 0, 7, 7, 22, 22, 17, 7, 7, 7, 19, 0, 7, 33, 0, 33, 7, 13, 36, 36, 33, 33, 33, 0, 7, 7, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
