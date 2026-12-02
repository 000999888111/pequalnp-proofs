import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6938 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 17 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1775647146 : Nat) + (3062910845 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1775647146 : Nat) + (3062910845 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1775647146 : Nat) + (3062910845 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1775647146 : Nat) + (3062910845 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 18 (fun j i => Nat.testBit (([17, 18, 30, 20, 24, 12, 27, 29, 60, 57, 58, 63, 23, 5, 35, 40, 46, 36] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 19, 31, 21, 25, 28, 25, 25, 56, 49, 59, 59, 21, 21, 51, 56, 62, 53, 19, 0, 26, 16, 26, 28, 26, 31, 62, 59, 50, 62, 19, 21, 51, 56, 62, 54, 31, 26, 0, 28, 28, 28, 31, 31, 62, 62, 62, 62, 31, 31, 62, 62, 62, 62, 21, 16, 28, 0, 28, 28, 31, 28, 28, 56, 62, 62, 21, 21, 54, 56, 62, 4, 25, 26, 28, 28, 0, 28, 26, 28, 56, 56, 56, 62, 31, 28, 59, 56, 62, 56, 28, 28, 28, 28, 28, 0, 31, 28, 44, 56, 62, 62, 31, 4, 47, 44, 44, 44, 25, 26, 31, 31, 26, 31, 0, 31, 62, 59, 59, 59, 31, 31, 59, 59, 62, 62, 25, 31, 31, 28, 28, 28, 31, 0, 28, 25, 62, 31, 31, 21, 59, 56, 62, 53, 56, 62, 62, 28, 56, 44, 62, 28, 0, 56, 62, 62, 62, 53, 62, 56, 62, 44, 49, 59, 62, 56, 56, 56, 59, 25, 56, 0, 59, 59, 59, 53, 59, 56, 62, 56, 59, 50, 62, 62, 56, 62, 59, 62, 62, 59, 0, 62, 62, 62, 59, 56, 62, 62, 59, 62, 62, 62, 62, 62, 59, 31, 62, 59, 62, 0, 31, 53, 59, 62, 62, 62, 21, 19, 31, 21, 31, 31, 31, 31, 62, 59, 62, 31, 0, 21, 51, 62, 62, 54, 21, 21, 31, 21, 28, 4, 31, 21, 53, 53, 62, 53, 21, 0, 39, 45, 47, 4, 51, 51, 62, 54, 59, 47, 59, 59, 62, 59, 59, 59, 51, 39, 0, 33, 47, 39, 56, 56, 62, 56, 56, 44, 59, 56, 56, 56, 56, 62, 62, 45, 33, 0, 44, 44, 62, 62, 62, 62, 62, 44, 62, 62, 62, 62, 62, 62, 62, 47, 47, 44, 0, 44, 53, 54, 62, 4, 56, 44, 62, 53, 44, 56, 62, 62, 54, 4, 39, 44, 44, 0] : List Nat).getD (j.val * 18 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
