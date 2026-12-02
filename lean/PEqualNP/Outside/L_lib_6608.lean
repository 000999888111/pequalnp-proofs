import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6608 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2121870235 : Nat) + (1504564170 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2121870235 : Nat) + (1504564170 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2121870235 : Nat) + (1504564170 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2121870235 : Nat) + (1504564170 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([26, 22, 4, 21, 13, 50, 59, 11, 33, 8, 7, 55, 38, 56, 62] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 18, 24, 31, 31, 58, 58, 10, 58, 24, 31, 63, 58, 58, 58, 18, 0, 6, 23, 31, 54, 63, 31, 54, 24, 23, 54, 54, 58, 54, 24, 6, 0, 5, 12, 54, 63, 15, 37, 12, 6, 54, 36, 52, 54, 31, 23, 5, 0, 5, 54, 63, 31, 49, 24, 23, 23, 54, 61, 63, 31, 31, 12, 5, 0, 63, 63, 15, 45, 12, 15, 63, 45, 61, 63, 58, 54, 54, 54, 63, 0, 58, 58, 49, 58, 54, 54, 54, 58, 58, 58, 63, 63, 63, 63, 58, 0, 43, 57, 58, 63, 63, 63, 58, 63, 10, 31, 15, 31, 15, 58, 43, 0, 43, 10, 15, 63, 43, 58, 63, 58, 54, 37, 49, 45, 49, 57, 43, 0, 32, 37, 49, 37, 57, 63, 24, 24, 12, 24, 12, 58, 58, 10, 32, 0, 15, 63, 42, 24, 58, 31, 23, 6, 23, 15, 54, 63, 15, 37, 15, 0, 23, 6, 63, 63, 63, 54, 54, 23, 63, 54, 63, 63, 49, 63, 23, 0, 54, 63, 63, 58, 54, 36, 54, 45, 54, 63, 43, 37, 42, 6, 54, 0, 58, 54, 58, 58, 52, 61, 61, 58, 58, 58, 57, 24, 63, 63, 58, 0, 58, 58, 54, 54, 63, 63, 58, 63, 63, 63, 58, 63, 63, 54, 58, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
