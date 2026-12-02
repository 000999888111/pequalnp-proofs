import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6774 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1417295388 : Nat) + (2715273231 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1417295388 : Nat) + (2715273231 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1417295388 : Nat) + (2715273231 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1417295388 : Nat) + (2715273231 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([9, 46, 43, 56, 61, 55, 10, 19, 21, 4, 30, 52, 34, 49] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 45, 41, 57, 57, 59, 11, 27, 29, 8, 31, 60, 42, 57, 45, 0, 42, 62, 62, 62, 42, 62, 62, 44, 62, 62, 42, 62, 41, 42, 0, 59, 59, 59, 42, 59, 59, 45, 62, 62, 42, 59, 57, 62, 59, 0, 60, 62, 58, 59, 60, 60, 62, 60, 58, 57, 57, 62, 59, 60, 0, 53, 62, 59, 53, 60, 62, 60, 62, 57, 59, 62, 59, 62, 53, 0, 62, 51, 53, 53, 62, 53, 51, 53, 11, 42, 42, 58, 62, 62, 0, 27, 31, 14, 14, 62, 42, 59, 27, 62, 59, 59, 59, 51, 27, 0, 23, 23, 31, 53, 51, 51, 29, 62, 59, 60, 53, 53, 31, 23, 0, 5, 31, 53, 53, 53, 8, 44, 45, 60, 60, 53, 14, 23, 5, 0, 14, 36, 38, 53, 31, 62, 62, 62, 62, 62, 14, 31, 31, 14, 0, 62, 62, 62, 60, 62, 62, 60, 60, 53, 62, 53, 53, 36, 62, 0, 38, 53, 42, 42, 42, 58, 62, 51, 42, 51, 53, 38, 62, 38, 0, 51, 57, 62, 59, 57, 57, 53, 59, 51, 53, 53, 62, 53, 51, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
