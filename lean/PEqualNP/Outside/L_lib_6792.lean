import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6792 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3245291381 : Nat) + (2990185719 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3245291381 : Nat) + (2990185719 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3245291381 : Nat) + (2990185719 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3245291381 : Nat) + (2990185719 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([30, 43, 63, 57, 51, 21, 33, 39, 52, 9, 24, 10, 18, 4] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 62, 62, 62, 62, 29, 62, 62, 62, 29, 28, 26, 26, 28, 62, 0, 59, 59, 59, 59, 41, 35, 62, 41, 59, 11, 59, 46, 62, 59, 0, 59, 59, 55, 59, 55, 62, 59, 62, 62, 62, 62, 62, 59, 59, 0, 59, 29, 41, 59, 56, 41, 56, 59, 59, 56, 62, 59, 59, 59, 0, 55, 35, 55, 55, 59, 59, 59, 50, 55, 29, 59, 55, 29, 55, 0, 1, 55, 20, 29, 29, 29, 23, 20, 62, 41, 59, 41, 35, 1, 0, 35, 48, 41, 56, 41, 50, 1, 62, 35, 55, 59, 55, 55, 35, 0, 55, 45, 62, 46, 55, 7, 62, 62, 62, 56, 55, 20, 48, 55, 0, 56, 56, 62, 54, 20, 29, 41, 59, 41, 59, 29, 41, 45, 56, 0, 25, 11, 27, 1, 28, 59, 62, 56, 59, 29, 56, 62, 56, 25, 0, 26, 26, 28, 26, 11, 62, 59, 59, 29, 41, 46, 62, 11, 26, 0, 26, 14, 26, 59, 62, 59, 50, 23, 50, 55, 54, 27, 26, 26, 0, 20, 28, 46, 62, 56, 55, 20, 1, 7, 20, 1, 28, 14, 20, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
