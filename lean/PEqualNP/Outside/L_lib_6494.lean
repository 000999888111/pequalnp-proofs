import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6494 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2582358874 : Nat) + (1232156056 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2582358874 : Nat) + (1232156056 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2582358874 : Nat) + (1232156056 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2582358874 : Nat) + (1232156056 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([28, 39, 42, 59, 62, 4, 22, 44, 8, 13, 31, 1, 16, 21, 52] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 63, 60, 63, 60, 20, 30, 60, 12, 29, 30, 29, 20, 29, 60, 63, 0, 47, 63, 63, 38, 55, 47, 47, 47, 63, 37, 55, 55, 55, 60, 47, 0, 58, 58, 46, 58, 46, 10, 47, 63, 43, 58, 63, 60, 63, 63, 58, 0, 63, 63, 63, 63, 58, 63, 63, 57, 58, 63, 63, 60, 63, 58, 63, 0, 60, 30, 60, 60, 63, 63, 63, 60, 63, 60, 20, 38, 46, 63, 60, 0, 20, 12, 12, 12, 30, 5, 20, 20, 20, 30, 55, 58, 63, 30, 20, 0, 60, 30, 30, 30, 20, 20, 20, 20, 60, 47, 46, 63, 60, 12, 60, 0, 12, 12, 63, 41, 60, 61, 60, 12, 47, 10, 58, 60, 12, 30, 12, 0, 12, 30, 0, 0, 29, 60, 29, 47, 47, 63, 63, 12, 30, 12, 12, 0, 29, 5, 29, 29, 61, 30, 63, 63, 63, 63, 30, 30, 63, 30, 29, 0, 29, 30, 29, 63, 29, 37, 43, 57, 63, 5, 20, 41, 0, 5, 29, 0, 0, 5, 49, 20, 55, 58, 58, 60, 20, 20, 60, 0, 29, 30, 0, 0, 20, 20, 29, 55, 63, 63, 63, 20, 20, 61, 29, 29, 29, 5, 20, 0, 20, 60, 55, 60, 63, 60, 20, 20, 60, 60, 61, 63, 49, 20, 20, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
