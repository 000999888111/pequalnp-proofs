import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6488 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2592074001 : Nat) + (3371430806 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2592074001 : Nat) + (3371430806 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2592074001 : Nat) + (3371430806 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2592074001 : Nat) + (3371430806 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([34, 28, 8, 33, 4, 22, 11, 59, 39, 13, 44, 14, 62, 19, 48] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 60, 42, 35, 38, 50, 43, 58, 38, 43, 42, 42, 58, 51, 50, 60, 0, 24, 61, 12, 30, 30, 61, 61, 29, 60, 30, 60, 30, 60, 42, 24, 0, 32, 12, 30, 10, 58, 43, 12, 12, 12, 60, 26, 56, 35, 61, 32, 0, 37, 51, 43, 57, 37, 37, 37, 43, 61, 51, 32, 38, 12, 12, 37, 0, 6, 12, 61, 38, 12, 12, 12, 60, 23, 32, 50, 30, 30, 51, 6, 0, 30, 58, 38, 30, 60, 30, 30, 23, 50, 43, 30, 10, 43, 12, 30, 0, 43, 43, 9, 43, 10, 58, 3, 58, 58, 61, 58, 57, 61, 58, 43, 0, 51, 61, 61, 58, 58, 51, 58, 38, 61, 43, 37, 38, 38, 43, 51, 0, 37, 38, 38, 38, 51, 51, 43, 29, 12, 37, 12, 30, 9, 61, 37, 0, 12, 12, 61, 29, 61, 42, 60, 12, 37, 12, 60, 43, 61, 38, 12, 0, 12, 60, 61, 60, 42, 30, 12, 43, 12, 30, 10, 58, 38, 12, 12, 0, 30, 30, 60, 58, 60, 60, 61, 60, 30, 58, 58, 38, 61, 60, 30, 0, 58, 60, 51, 30, 26, 51, 23, 23, 3, 51, 51, 29, 61, 30, 58, 0, 51, 50, 60, 56, 32, 32, 50, 58, 58, 51, 61, 60, 60, 60, 51, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
