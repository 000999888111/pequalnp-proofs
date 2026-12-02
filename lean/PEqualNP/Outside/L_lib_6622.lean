import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6622 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((197073255 : Nat) + (3776863032 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((197073255 : Nat) + (3776863032 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((197073255 : Nat) + (3776863032 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((197073255 : Nat) + (3776863032 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([6, 61, 62, 11, 35, 41, 12, 56, 36, 49, 50, 23, 5, 0, 25, 20] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 60, 54, 15, 39, 47, 14, 60, 38, 55, 54, 22, 7, 4, 31, 22, 60, 0, 60, 59, 59, 57, 60, 60, 60, 57, 60, 55, 53, 60, 57, 60, 54, 60, 0, 59, 59, 60, 60, 60, 60, 60, 58, 55, 60, 60, 60, 60, 15, 59, 59, 0, 3, 9, 15, 59, 47, 59, 59, 31, 15, 10, 9, 31, 39, 59, 59, 3, 0, 33, 47, 59, 39, 33, 34, 55, 39, 34, 59, 55, 47, 57, 60, 9, 33, 0, 45, 57, 45, 57, 59, 59, 45, 33, 57, 60, 14, 60, 60, 15, 47, 45, 0, 60, 4, 60, 60, 31, 13, 4, 29, 28, 60, 60, 60, 59, 59, 57, 60, 0, 60, 57, 58, 60, 60, 48, 57, 60, 38, 60, 60, 47, 39, 45, 4, 60, 0, 53, 54, 55, 4, 32, 60, 4, 55, 57, 60, 59, 33, 57, 60, 57, 53, 0, 48, 55, 53, 48, 57, 53, 54, 60, 58, 59, 34, 59, 60, 58, 54, 48, 0, 55, 55, 48, 59, 54, 22, 55, 55, 31, 55, 59, 31, 60, 55, 55, 55, 0, 7, 22, 31, 22, 7, 53, 60, 15, 39, 45, 13, 60, 4, 53, 55, 7, 0, 4, 29, 4, 4, 60, 60, 10, 34, 33, 4, 48, 32, 48, 48, 22, 4, 0, 9, 4, 31, 57, 60, 9, 59, 57, 29, 57, 60, 57, 59, 31, 29, 9, 0, 29, 22, 60, 60, 31, 55, 60, 28, 60, 4, 53, 54, 22, 4, 4, 29, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
