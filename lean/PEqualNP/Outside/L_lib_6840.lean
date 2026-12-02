import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6840 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3278182172 : Nat) + (801829657 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3278182172 : Nat) + (801829657 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3278182172 : Nat) + (801829657 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3278182172 : Nat) + (801829657 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([21, 31, 3, 10, 16, 22, 55, 49, 58, 61, 9, 32, 4, 46] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 29, 23, 29, 20, 23, 53, 53, 63, 53, 29, 53, 20, 63, 29, 0, 27, 27, 29, 23, 63, 63, 63, 63, 29, 63, 29, 63, 23, 27, 0, 11, 19, 23, 39, 33, 50, 63, 11, 34, 7, 43, 29, 27, 11, 0, 26, 26, 63, 50, 42, 63, 11, 42, 14, 42, 20, 29, 19, 26, 0, 20, 53, 48, 50, 60, 17, 48, 20, 62, 23, 23, 23, 26, 20, 0, 23, 53, 62, 63, 29, 52, 20, 62, 53, 63, 39, 63, 53, 23, 0, 53, 63, 63, 63, 53, 53, 63, 53, 63, 33, 50, 48, 53, 53, 0, 50, 53, 33, 48, 53, 63, 63, 63, 50, 42, 50, 62, 63, 50, 0, 63, 43, 50, 62, 62, 53, 63, 63, 63, 60, 63, 63, 53, 63, 0, 29, 60, 60, 63, 29, 29, 11, 11, 17, 29, 63, 33, 43, 29, 0, 33, 13, 43, 53, 63, 34, 42, 48, 52, 53, 48, 50, 60, 33, 0, 0, 42, 20, 29, 7, 14, 20, 20, 53, 53, 62, 60, 13, 0, 0, 38, 63, 63, 43, 42, 62, 62, 63, 63, 62, 63, 43, 42, 38, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
