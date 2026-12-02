import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6726 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((293178949 : Nat) + (2766583339 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((293178949 : Nat) + (2766583339 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((293178949 : Nat) + (2766583339 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((293178949 : Nat) + (2766583339 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([19, 35, 32, 44, 2, 42, 50, 22, 21, 49, 41, 11, 47, 55, 16] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 51, 51, 62, 18, 59, 51, 23, 23, 51, 59, 27, 59, 51, 18, 51, 0, 34, 46, 34, 43, 51, 51, 51, 51, 43, 43, 43, 51, 51, 51, 34, 0, 40, 34, 40, 48, 52, 52, 48, 40, 43, 46, 52, 48, 62, 46, 40, 0, 46, 46, 62, 62, 60, 60, 40, 46, 46, 62, 60, 18, 34, 34, 46, 0, 34, 34, 18, 23, 51, 43, 3, 46, 51, 18, 59, 43, 40, 46, 34, 0, 34, 62, 62, 59, 43, 43, 46, 62, 56, 51, 51, 48, 62, 34, 34, 0, 18, 52, 51, 59, 59, 62, 51, 48, 23, 51, 52, 62, 18, 62, 18, 0, 23, 52, 62, 31, 62, 23, 18, 23, 51, 52, 60, 23, 62, 52, 23, 0, 17, 57, 31, 39, 23, 17, 51, 51, 48, 60, 51, 59, 51, 52, 17, 0, 57, 59, 59, 51, 48, 59, 43, 40, 40, 43, 43, 59, 62, 57, 57, 0, 43, 43, 59, 57, 27, 43, 43, 46, 3, 43, 59, 31, 31, 59, 43, 0, 43, 59, 27, 59, 43, 46, 46, 46, 46, 62, 62, 39, 59, 43, 43, 0, 39, 62, 51, 51, 52, 62, 51, 62, 51, 23, 23, 51, 59, 59, 39, 0, 52, 18, 51, 48, 60, 18, 56, 48, 18, 17, 48, 57, 27, 62, 52, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
