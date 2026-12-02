import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7152 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((970192796 : Nat) + (4016760860 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((970192796 : Nat) + (4016760860 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((970192796 : Nat) + (4016760860 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((970192796 : Nat) + (4016760860 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([27, 36, 17, 23, 54, 53, 51, 3, 56, 20, 9, 10, 29, 15, 63] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 0, 19, 19, 18, 19, 19, 11, 25, 18, 11, 11, 25, 11, 31, 0, 0, 0, 5, 38, 37, 32, 0, 32, 52, 0, 0, 5, 5, 37, 19, 0, 0, 19, 18, 21, 19, 1, 25, 21, 1, 0, 21, 1, 19, 19, 5, 19, 0, 55, 21, 19, 19, 18, 21, 1, 6, 21, 31, 31, 18, 38, 18, 55, 0, 52, 50, 6, 48, 52, 0, 6, 21, 6, 55, 19, 37, 21, 21, 52, 0, 55, 1, 48, 21, 1, 0, 21, 5, 55, 19, 32, 19, 19, 50, 55, 0, 19, 48, 18, 1, 11, 19, 11, 55, 11, 0, 1, 19, 6, 1, 19, 0, 0, 0, 1, 11, 1, 11, 11, 25, 32, 25, 18, 48, 48, 48, 0, 0, 48, 25, 26, 25, 11, 60, 18, 52, 21, 21, 52, 21, 18, 0, 48, 0, 0, 0, 21, 5, 21, 11, 0, 1, 1, 0, 1, 1, 1, 25, 0, 0, 11, 25, 11, 11, 11, 0, 0, 6, 6, 0, 11, 11, 26, 0, 11, 0, 11, 11, 11, 25, 5, 21, 21, 21, 21, 19, 1, 25, 21, 25, 11, 0, 31, 31, 11, 5, 1, 31, 6, 5, 11, 11, 11, 5, 11, 11, 31, 0, 31, 31, 37, 19, 31, 55, 55, 55, 11, 60, 21, 11, 11, 31, 31, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
