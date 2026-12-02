import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6334 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2396195169 : Nat) + (3854091751 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2396195169 : Nat) + (3854091751 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2396195169 : Nat) + (3854091751 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2396195169 : Nat) + (3854091751 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([5, 11, 25, 26, 33, 51, 6, 8, 16, 52, 56, 34, 61, 39, 62, 23] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 15, 29, 30, 1, 49, 7, 13, 21, 36, 60, 36, 45, 7, 60, 21, 15, 0, 9, 10, 43, 59, 15, 10, 24, 60, 59, 43, 59, 43, 59, 19, 29, 9, 0, 24, 57, 59, 30, 24, 24, 60, 57, 59, 57, 59, 60, 29, 30, 10, 24, 0, 59, 59, 30, 24, 24, 60, 24, 50, 60, 59, 30, 30, 1, 43, 57, 59, 0, 49, 36, 41, 49, 49, 57, 35, 57, 35, 60, 49, 49, 59, 59, 59, 49, 0, 54, 59, 50, 54, 59, 50, 59, 35, 59, 19, 7, 15, 30, 30, 36, 54, 0, 14, 18, 54, 60, 2, 60, 7, 54, 7, 13, 10, 24, 24, 41, 59, 14, 0, 24, 60, 24, 10, 60, 45, 60, 30, 21, 24, 24, 24, 49, 50, 18, 24, 0, 48, 48, 50, 60, 54, 60, 21, 36, 60, 60, 60, 49, 54, 54, 60, 48, 0, 60, 54, 60, 54, 60, 54, 60, 59, 57, 24, 57, 59, 60, 24, 48, 60, 0, 50, 60, 60, 60, 60, 36, 43, 59, 50, 35, 50, 2, 10, 50, 54, 50, 0, 60, 35, 54, 54, 45, 59, 57, 60, 57, 59, 60, 60, 60, 60, 60, 60, 0, 45, 60, 29, 7, 43, 59, 59, 35, 35, 7, 45, 54, 54, 60, 35, 45, 0, 54, 7, 60, 59, 60, 30, 60, 59, 54, 60, 60, 60, 60, 54, 60, 54, 0, 54, 21, 19, 29, 30, 49, 19, 7, 30, 21, 54, 60, 54, 29, 7, 54, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
