import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6412 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((632625287 : Nat) + (502048635 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((632625287 : Nat) + (502048635 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((632625287 : Nat) + (502048635 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((632625287 : Nat) + (502048635 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 17 (fun j i => Nat.testBit (([11, 12, 7, 29, 20, 47, 60, 2, 1, 35, 36, 41, 42, 53, 54, 59, 24] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 15, 15, 31, 31, 43, 63, 10, 9, 43, 46, 43, 43, 63, 63, 43, 27, 15, 0, 15, 28, 28, 46, 44, 14, 13, 46, 44, 44, 46, 61, 62, 63, 28, 15, 15, 0, 31, 22, 39, 63, 6, 5, 39, 39, 43, 46, 39, 39, 63, 31, 31, 28, 31, 0, 28, 63, 61, 31, 25, 63, 61, 61, 63, 61, 63, 63, 28, 31, 28, 22, 28, 0, 63, 52, 22, 17, 52, 52, 61, 62, 52, 52, 63, 28, 43, 46, 39, 63, 63, 0, 63, 46, 43, 43, 46, 43, 46, 63, 63, 63, 63, 63, 44, 63, 61, 52, 63, 0, 62, 61, 63, 52, 61, 62, 61, 62, 63, 28, 10, 14, 6, 31, 22, 46, 62, 0, 3, 34, 34, 43, 34, 52, 34, 43, 10, 9, 13, 5, 25, 17, 43, 61, 3, 0, 3, 5, 9, 43, 49, 52, 57, 25, 43, 46, 39, 63, 52, 43, 63, 34, 3, 0, 39, 43, 43, 49, 39, 43, 57, 46, 44, 39, 61, 52, 46, 52, 34, 5, 39, 0, 44, 46, 52, 52, 63, 52, 43, 44, 43, 61, 61, 43, 61, 43, 9, 43, 44, 0, 43, 61, 63, 57, 57, 43, 46, 46, 63, 62, 46, 62, 34, 43, 43, 46, 43, 0, 63, 62, 43, 10, 63, 61, 39, 61, 52, 63, 61, 52, 49, 49, 52, 61, 63, 0, 52, 63, 61, 63, 62, 39, 63, 52, 63, 62, 34, 52, 39, 52, 63, 62, 52, 0, 63, 62, 43, 63, 63, 63, 63, 63, 63, 43, 57, 43, 63, 57, 43, 63, 63, 0, 57, 27, 28, 31, 28, 28, 63, 28, 10, 25, 57, 52, 57, 10, 61, 62, 57, 0] : List Nat).getD (j.val * 17 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
