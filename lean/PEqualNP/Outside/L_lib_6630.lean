import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6630 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((837850988 : Nat) + (3686510198 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((837850988 : Nat) + (3686510198 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((837850988 : Nat) + (3686510198 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((837850988 : Nat) + (3686510198 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([3, 15, 9, 10, 6, 12, 29, 5, 36, 23, 62, 33, 43, 51, 48] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 11, 11, 11, 7, 14, 31, 7, 39, 19, 58, 35, 35, 35, 50, 11, 0, 13, 14, 14, 14, 31, 13, 46, 31, 46, 39, 11, 39, 61, 11, 13, 0, 11, 14, 13, 25, 13, 44, 31, 61, 1, 11, 35, 40, 11, 14, 11, 0, 14, 14, 31, 14, 46, 31, 58, 40, 11, 58, 58, 7, 14, 14, 14, 0, 14, 31, 7, 4, 7, 54, 39, 46, 54, 54, 14, 14, 13, 14, 14, 0, 13, 13, 44, 31, 46, 44, 46, 61, 44, 31, 31, 25, 31, 31, 13, 0, 13, 61, 31, 61, 61, 61, 61, 61, 7, 13, 13, 14, 7, 13, 13, 0, 4, 7, 61, 1, 39, 39, 32, 39, 46, 44, 46, 4, 44, 61, 4, 0, 54, 54, 32, 46, 54, 32, 19, 31, 31, 31, 7, 31, 31, 7, 54, 0, 54, 39, 39, 19, 54, 58, 46, 61, 58, 54, 46, 61, 61, 54, 54, 0, 61, 58, 58, 58, 35, 39, 1, 40, 39, 44, 61, 1, 32, 39, 61, 0, 35, 35, 32, 35, 11, 11, 11, 46, 46, 61, 39, 46, 39, 58, 35, 0, 35, 58, 35, 39, 35, 58, 54, 61, 61, 39, 54, 19, 58, 35, 35, 0, 50, 50, 61, 40, 58, 54, 44, 61, 32, 32, 54, 58, 32, 58, 50, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
