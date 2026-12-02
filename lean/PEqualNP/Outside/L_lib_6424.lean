import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6424 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2165041984 : Nat) + (3391077739 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2165041984 : Nat) + (3391077739 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2165041984 : Nat) + (3391077739 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2165041984 : Nat) + (3391077739 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([38, 14, 52, 62, 31, 37, 44, 32, 8, 42, 11, 16, 50, 19, 57, 35] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 46, 54, 54, 55, 39, 46, 36, 46, 46, 46, 54, 54, 55, 61, 39, 46, 0, 60, 46, 30, 46, 46, 46, 12, 46, 10, 30, 58, 30, 61, 46, 54, 60, 0, 60, 61, 53, 60, 36, 60, 60, 61, 20, 54, 55, 61, 55, 54, 46, 60, 0, 30, 61, 60, 60, 60, 58, 58, 60, 58, 58, 61, 58, 55, 30, 61, 30, 0, 61, 61, 61, 30, 58, 27, 30, 58, 27, 61, 55, 39, 46, 53, 61, 61, 0, 36, 36, 41, 46, 41, 53, 55, 55, 61, 39, 46, 46, 60, 60, 61, 36, 0, 36, 12, 46, 46, 60, 60, 61, 61, 46, 36, 46, 36, 60, 61, 36, 36, 0, 0, 34, 41, 0, 34, 34, 56, 34, 46, 12, 60, 60, 30, 41, 12, 0, 0, 10, 10, 0, 58, 27, 56, 41, 46, 46, 60, 58, 58, 46, 46, 34, 10, 0, 10, 58, 58, 58, 58, 34, 46, 10, 61, 58, 27, 41, 46, 41, 10, 10, 0, 27, 58, 27, 41, 3, 54, 30, 20, 60, 30, 53, 60, 0, 0, 58, 27, 0, 18, 18, 56, 34, 54, 58, 54, 58, 58, 55, 60, 34, 58, 58, 58, 18, 0, 18, 58, 34, 55, 30, 55, 58, 27, 55, 61, 34, 27, 58, 27, 18, 18, 0, 27, 3, 61, 61, 61, 61, 61, 61, 61, 56, 56, 58, 41, 56, 58, 27, 0, 41, 39, 46, 55, 58, 55, 39, 46, 34, 41, 34, 3, 34, 34, 3, 41, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
