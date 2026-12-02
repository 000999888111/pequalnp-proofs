import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6624 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3613470753 : Nat) + (4015033706 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3613470753 : Nat) + (4015033706 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3613470753 : Nat) + (4015033706 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3613470753 : Nat) + (4015033706 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([0, 21, 13, 37, 35, 38, 52, 47, 61, 22, 31, 25, 28, 40] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 20, 9, 36, 34, 36, 48, 46, 60, 20, 29, 17, 20, 32, 20, 0, 29, 53, 55, 55, 53, 55, 53, 23, 29, 29, 29, 60, 9, 29, 0, 45, 45, 46, 60, 45, 45, 29, 29, 29, 29, 45, 36, 53, 45, 0, 39, 39, 53, 45, 53, 55, 55, 53, 60, 45, 34, 55, 45, 39, 0, 39, 55, 39, 55, 55, 55, 51, 60, 41, 36, 55, 46, 39, 39, 0, 36, 46, 60, 6, 55, 60, 60, 46, 48, 53, 60, 53, 55, 36, 0, 60, 60, 20, 60, 60, 60, 60, 46, 55, 45, 45, 39, 46, 60, 0, 45, 55, 15, 45, 60, 46, 60, 53, 45, 53, 55, 60, 60, 45, 0, 60, 29, 29, 60, 60, 20, 23, 29, 55, 55, 6, 20, 55, 60, 0, 23, 29, 20, 60, 29, 29, 29, 55, 55, 55, 60, 15, 29, 23, 0, 29, 29, 60, 17, 29, 29, 53, 51, 60, 60, 45, 29, 29, 29, 0, 29, 41, 20, 29, 29, 60, 60, 60, 60, 60, 60, 20, 29, 29, 0, 60, 32, 60, 45, 45, 41, 46, 60, 46, 60, 60, 60, 41, 60, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
