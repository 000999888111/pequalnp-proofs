import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6678 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4201277048 : Nat) + (2363316846 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((4201277048 : Nat) + (2363316846 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((4201277048 : Nat) + (2363316846 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((4201277048 : Nat) + (2363316846 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([10, 44, 4, 37, 3, 43, 58, 34, 48, 22, 55, 28, 9, 27, 21] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 42, 12, 47, 11, 42, 42, 42, 56, 26, 62, 26, 11, 26, 26, 42, 0, 36, 45, 47, 47, 62, 42, 60, 62, 62, 60, 45, 62, 61, 12, 36, 0, 36, 7, 47, 62, 36, 36, 20, 53, 20, 12, 26, 20, 47, 45, 36, 0, 39, 47, 62, 39, 53, 53, 53, 61, 45, 61, 53, 11, 47, 7, 39, 0, 11, 42, 2, 49, 23, 39, 26, 11, 11, 23, 42, 47, 47, 47, 11, 0, 42, 42, 57, 62, 47, 62, 11, 11, 61, 42, 62, 62, 62, 42, 42, 0, 42, 56, 62, 62, 62, 57, 26, 62, 42, 42, 36, 39, 2, 42, 42, 0, 32, 18, 39, 62, 42, 42, 53, 56, 60, 36, 53, 49, 57, 56, 32, 0, 20, 53, 60, 57, 57, 53, 26, 62, 20, 53, 23, 62, 62, 18, 20, 0, 23, 20, 26, 26, 23, 62, 62, 53, 53, 39, 47, 62, 39, 53, 23, 0, 62, 61, 23, 53, 26, 60, 20, 61, 26, 62, 62, 62, 60, 20, 62, 0, 24, 26, 20, 11, 45, 12, 45, 11, 11, 57, 42, 57, 26, 61, 24, 0, 11, 1, 26, 62, 26, 61, 11, 11, 26, 42, 57, 26, 23, 26, 11, 0, 23, 26, 61, 20, 53, 23, 61, 62, 53, 53, 23, 53, 20, 1, 23, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
