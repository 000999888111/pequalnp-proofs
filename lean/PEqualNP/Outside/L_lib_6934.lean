import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6934 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3053418465 : Nat) + (2854802019 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3053418465 : Nat) + (2854802019 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3053418465 : Nat) + (2854802019 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3053418465 : Nat) + (2854802019 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([47, 33, 38, 44, 9, 0, 10, 57, 51, 53, 28, 31, 7, 17] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 45, 39, 45, 45, 45, 43, 45, 55, 55, 62, 15, 39, 55, 45, 0, 39, 45, 1, 1, 43, 49, 49, 49, 60, 55, 39, 49, 39, 39, 0, 36, 45, 36, 42, 62, 55, 55, 62, 62, 39, 55, 45, 45, 36, 0, 45, 40, 42, 60, 62, 60, 60, 62, 45, 60, 45, 1, 45, 45, 0, 1, 11, 25, 49, 49, 25, 27, 15, 25, 45, 1, 36, 40, 1, 0, 2, 56, 50, 52, 4, 30, 4, 1, 43, 43, 42, 42, 11, 2, 0, 58, 58, 62, 30, 30, 15, 27, 45, 49, 62, 60, 25, 56, 58, 0, 49, 49, 60, 27, 55, 49, 55, 49, 55, 62, 49, 50, 58, 49, 0, 55, 62, 55, 55, 49, 55, 49, 55, 60, 49, 52, 62, 49, 55, 0, 60, 55, 55, 49, 62, 60, 62, 60, 25, 4, 30, 60, 62, 60, 0, 30, 30, 25, 15, 55, 62, 62, 27, 30, 30, 27, 55, 55, 30, 0, 15, 27, 39, 39, 39, 45, 15, 4, 15, 55, 55, 55, 30, 15, 0, 3, 55, 49, 55, 60, 25, 1, 27, 49, 49, 49, 25, 27, 3, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
