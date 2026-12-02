import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6342 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((942613495 : Nat) + (1520659870 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((942613495 : Nat) + (1520659870 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((942613495 : Nat) + (1520659870 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((942613495 : Nat) + (1520659870 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([36, 45, 27, 57, 40, 46, 60, 29, 9, 6, 33, 34, 39, 53, 48, 18] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 44, 63, 61, 44, 44, 52, 61, 44, 38, 37, 38, 38, 52, 52, 54, 44, 0, 63, 61, 44, 47, 61, 61, 41, 47, 41, 47, 47, 61, 61, 63, 63, 63, 0, 25, 58, 63, 63, 31, 25, 31, 51, 58, 63, 63, 58, 26, 61, 61, 25, 0, 56, 63, 61, 61, 41, 63, 41, 58, 63, 61, 56, 58, 44, 44, 58, 56, 0, 44, 56, 61, 41, 44, 41, 32, 47, 61, 56, 58, 44, 47, 63, 63, 44, 0, 44, 63, 47, 38, 47, 38, 47, 63, 58, 58, 52, 61, 63, 61, 56, 44, 0, 61, 61, 54, 61, 58, 63, 61, 56, 58, 61, 61, 31, 61, 61, 63, 61, 0, 25, 31, 61, 63, 63, 61, 61, 31, 44, 41, 25, 41, 41, 47, 61, 25, 0, 15, 41, 41, 47, 61, 56, 26, 38, 47, 31, 63, 44, 38, 54, 31, 15, 0, 38, 38, 38, 54, 54, 22, 37, 41, 51, 41, 41, 47, 61, 61, 41, 38, 0, 32, 37, 37, 32, 51, 38, 47, 58, 58, 32, 38, 58, 63, 41, 38, 32, 0, 38, 54, 50, 50, 38, 47, 63, 63, 47, 47, 63, 63, 47, 38, 37, 38, 0, 37, 54, 54, 52, 61, 63, 61, 61, 63, 61, 61, 61, 54, 37, 54, 37, 0, 52, 54, 52, 61, 58, 56, 56, 58, 56, 61, 56, 54, 32, 50, 54, 52, 0, 50, 54, 63, 26, 58, 58, 58, 58, 31, 26, 22, 51, 50, 54, 54, 50, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
