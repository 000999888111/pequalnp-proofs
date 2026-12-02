import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6560 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3753370073 : Nat) + (1514542770 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3753370073 : Nat) + (1514542770 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3753370073 : Nat) + (1514542770 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3753370073 : Nat) + (1514542770 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([42, 3, 13, 39, 23, 14, 44, 50, 62, 33, 59, 26, 8, 17, 4] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 43, 47, 47, 63, 46, 46, 58, 58, 43, 58, 58, 40, 58, 46, 43, 0, 11, 35, 19, 11, 47, 51, 63, 35, 51, 19, 11, 19, 5, 47, 11, 0, 47, 29, 12, 45, 63, 63, 45, 63, 29, 12, 29, 12, 47, 35, 47, 0, 55, 47, 47, 55, 63, 35, 63, 63, 47, 55, 38, 63, 19, 29, 55, 0, 22, 63, 55, 63, 55, 63, 22, 29, 19, 22, 46, 11, 12, 47, 22, 0, 46, 58, 46, 47, 63, 10, 12, 29, 12, 46, 47, 45, 47, 63, 46, 0, 58, 46, 45, 63, 58, 40, 61, 12, 58, 51, 63, 55, 55, 58, 58, 0, 58, 51, 58, 58, 58, 51, 52, 58, 63, 63, 63, 63, 46, 46, 58, 0, 63, 63, 58, 58, 63, 52, 43, 35, 45, 35, 55, 47, 45, 51, 63, 0, 51, 58, 40, 1, 32, 58, 51, 63, 63, 63, 63, 63, 58, 63, 51, 0, 58, 58, 51, 63, 58, 19, 29, 63, 22, 10, 58, 58, 58, 58, 58, 0, 10, 19, 22, 40, 11, 12, 47, 29, 12, 40, 58, 58, 40, 58, 10, 0, 9, 12, 58, 19, 29, 55, 19, 29, 61, 51, 63, 1, 51, 19, 9, 0, 5, 46, 5, 12, 38, 22, 12, 12, 52, 52, 32, 63, 22, 12, 5, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
