import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6860 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((805275078 : Nat) + (2084375913 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((805275078 : Nat) + (2084375913 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((805275078 : Nat) + (2084375913 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((805275078 : Nat) + (2084375913 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([1, 15, 37, 38, 32, 62, 29, 52, 35, 42, 2, 23, 24, 50] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 13, 33, 39, 33, 63, 13, 49, 33, 41, 3, 5, 9, 49, 13, 0, 47, 47, 47, 63, 31, 63, 47, 47, 14, 31, 31, 63, 33, 47, 0, 39, 36, 63, 45, 36, 39, 47, 39, 55, 57, 55, 39, 47, 39, 0, 36, 54, 63, 54, 39, 46, 34, 55, 56, 54, 33, 47, 36, 36, 0, 56, 57, 36, 34, 34, 34, 55, 56, 34, 63, 63, 63, 54, 56, 0, 63, 54, 63, 46, 54, 63, 56, 54, 13, 31, 45, 63, 57, 63, 0, 28, 63, 63, 31, 31, 28, 63, 49, 63, 36, 54, 36, 54, 28, 0, 55, 56, 54, 55, 56, 54, 33, 47, 39, 39, 34, 63, 63, 55, 0, 34, 34, 55, 57, 34, 41, 47, 47, 46, 34, 46, 63, 56, 34, 0, 34, 63, 56, 34, 3, 14, 39, 34, 34, 54, 31, 54, 34, 34, 0, 3, 0, 34, 5, 31, 55, 55, 55, 63, 31, 55, 55, 63, 3, 0, 31, 55, 9, 31, 57, 56, 56, 56, 28, 56, 57, 56, 0, 31, 0, 56, 49, 63, 55, 54, 34, 54, 63, 54, 34, 34, 34, 55, 56, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
