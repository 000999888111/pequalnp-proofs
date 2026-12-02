import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6302 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1793028461 : Nat) + (671267543 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1793028461 : Nat) + (671267543 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1793028461 : Nat) + (671267543 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1793028461 : Nat) + (671267543 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([5, 8, 39, 44, 61, 41, 59, 49, 25, 32, 3, 23, 16, 30] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 9, 37, 37, 53, 37, 63, 53, 21, 37, 7, 21, 21, 31, 9, 0, 46, 40, 60, 40, 58, 57, 24, 40, 11, 31, 24, 28, 37, 46, 0, 46, 63, 37, 63, 55, 63, 37, 35, 55, 55, 63, 37, 40, 46, 0, 60, 40, 63, 60, 60, 40, 46, 63, 60, 62, 53, 60, 63, 60, 0, 57, 63, 57, 57, 60, 63, 63, 60, 63, 37, 40, 37, 40, 57, 0, 57, 57, 57, 40, 35, 63, 57, 63, 63, 58, 63, 63, 63, 57, 0, 57, 57, 58, 51, 63, 58, 63, 53, 57, 55, 60, 57, 57, 57, 0, 57, 48, 51, 55, 48, 63, 21, 24, 63, 60, 57, 57, 57, 57, 0, 57, 11, 31, 24, 31, 37, 40, 37, 40, 60, 40, 58, 48, 57, 0, 35, 55, 48, 62, 7, 11, 35, 46, 63, 35, 51, 51, 11, 35, 0, 7, 1, 31, 21, 31, 55, 63, 63, 63, 63, 55, 31, 55, 7, 0, 21, 31, 21, 24, 55, 60, 60, 57, 58, 48, 24, 48, 1, 21, 0, 28, 31, 28, 63, 62, 63, 63, 63, 63, 31, 62, 31, 31, 28, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
