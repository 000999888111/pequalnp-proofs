import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6430 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2645806705 : Nat) + (135826282 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2645806705 : Nat) + (135826282 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2645806705 : Nat) + (135826282 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2645806705 : Nat) + (135826282 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([38, 40, 52, 0, 17, 5, 23, 28, 33, 9, 47, 14, 51, 26] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 46, 54, 36, 55, 39, 55, 62, 39, 46, 46, 46, 55, 62, 46, 0, 60, 32, 57, 45, 63, 60, 32, 8, 46, 46, 58, 58, 54, 60, 0, 48, 53, 53, 55, 60, 53, 61, 63, 62, 55, 62, 36, 32, 48, 0, 1, 1, 22, 12, 32, 8, 46, 12, 50, 18, 55, 57, 53, 1, 0, 1, 19, 29, 49, 25, 63, 30, 49, 25, 39, 45, 53, 1, 1, 0, 7, 29, 1, 13, 45, 13, 55, 30, 55, 63, 55, 22, 19, 7, 0, 30, 55, 29, 63, 30, 55, 30, 62, 60, 60, 12, 29, 29, 30, 0, 61, 29, 63, 30, 63, 30, 39, 32, 53, 32, 49, 1, 55, 61, 0, 1, 45, 46, 49, 58, 46, 8, 61, 8, 25, 13, 29, 29, 1, 0, 45, 13, 57, 25, 46, 46, 63, 46, 63, 45, 63, 63, 45, 45, 0, 46, 63, 63, 46, 46, 62, 12, 30, 13, 30, 30, 46, 13, 46, 0, 63, 30, 55, 58, 55, 50, 49, 55, 55, 63, 49, 57, 63, 63, 0, 58, 62, 58, 62, 18, 25, 30, 30, 30, 58, 25, 63, 30, 58, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
