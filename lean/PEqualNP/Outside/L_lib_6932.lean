import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6932 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3275620308 : Nat) + (1122167271 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3275620308 : Nat) + (1122167271 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3275620308 : Nat) + (1122167271 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3275620308 : Nat) + (1122167271 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([19, 16, 21, 40, 25, 33, 4, 34, 55, 62, 31, 7, 43, 10, 45] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 17, 23, 59, 27, 51, 23, 51, 51, 63, 27, 23, 59, 27, 63, 17, 0, 17, 56, 17, 48, 0, 50, 52, 60, 29, 23, 59, 26, 61, 23, 17, 0, 61, 29, 17, 5, 52, 23, 63, 29, 23, 63, 29, 61, 59, 56, 61, 0, 56, 41, 44, 42, 63, 60, 63, 44, 42, 42, 44, 27, 17, 29, 56, 0, 41, 29, 59, 63, 63, 29, 29, 59, 27, 61, 51, 48, 17, 41, 41, 0, 36, 35, 51, 63, 63, 35, 41, 42, 41, 23, 0, 5, 44, 29, 36, 0, 36, 52, 60, 29, 5, 44, 0, 44, 51, 50, 52, 42, 59, 35, 36, 0, 51, 58, 63, 35, 42, 42, 44, 51, 52, 23, 63, 63, 51, 52, 51, 0, 63, 63, 23, 63, 63, 63, 63, 60, 63, 60, 63, 63, 60, 58, 63, 0, 63, 63, 63, 58, 63, 27, 29, 29, 63, 29, 63, 29, 63, 63, 63, 0, 23, 63, 27, 63, 23, 23, 23, 44, 29, 35, 5, 35, 23, 63, 23, 0, 35, 3, 5, 59, 59, 63, 42, 59, 41, 44, 42, 63, 63, 63, 35, 0, 42, 41, 27, 26, 29, 42, 27, 42, 0, 42, 63, 58, 27, 3, 42, 0, 44, 63, 61, 61, 44, 61, 41, 44, 44, 63, 63, 63, 5, 41, 44, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
