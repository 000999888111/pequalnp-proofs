import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6564 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1396632928 : Nat) + (1805482793 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1396632928 : Nat) + (1805482793 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1396632928 : Nat) + (1805482793 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1396632928 : Nat) + (1805482793 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([6, 55, 18, 35, 11, 21, 52, 32, 8, 25, 28, 62, 37, 44, 61] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 54, 22, 39, 7, 23, 54, 38, 12, 31, 22, 54, 39, 38, 63, 54, 0, 54, 39, 63, 53, 54, 54, 63, 63, 63, 63, 53, 63, 63, 22, 54, 0, 34, 27, 23, 54, 34, 26, 27, 26, 58, 54, 60, 63, 39, 39, 34, 0, 3, 53, 54, 34, 42, 49, 63, 63, 39, 47, 63, 7, 63, 27, 3, 0, 31, 63, 42, 9, 27, 31, 63, 47, 47, 63, 23, 53, 23, 53, 31, 0, 53, 53, 29, 29, 29, 63, 53, 60, 53, 54, 54, 54, 54, 63, 53, 0, 36, 60, 60, 60, 60, 53, 60, 60, 38, 54, 34, 34, 42, 53, 36, 0, 0, 49, 60, 60, 36, 36, 60, 12, 63, 26, 42, 9, 29, 60, 0, 0, 9, 12, 60, 36, 12, 60, 31, 63, 27, 49, 27, 29, 60, 49, 9, 0, 29, 63, 53, 60, 29, 22, 63, 26, 63, 31, 29, 60, 60, 12, 29, 0, 60, 60, 60, 60, 54, 63, 58, 63, 63, 63, 60, 60, 60, 63, 60, 0, 63, 60, 63, 39, 53, 54, 39, 47, 53, 53, 36, 36, 53, 60, 63, 0, 36, 53, 38, 63, 60, 47, 47, 60, 60, 36, 12, 60, 60, 60, 36, 0, 60, 63, 63, 63, 63, 63, 53, 60, 60, 60, 29, 60, 63, 53, 60, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
