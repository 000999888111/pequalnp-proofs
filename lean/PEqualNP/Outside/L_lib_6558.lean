import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6558 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1378268061 : Nat) + (1751362103 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1378268061 : Nat) + (1751362103 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1378268061 : Nat) + (1751362103 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1378268061 : Nat) + (1751362103 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([18, 3, 54, 30, 59, 25, 21, 34, 48, 36, 61, 8, 41, 15] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 19, 50, 26, 58, 27, 23, 50, 50, 52, 63, 26, 58, 31, 19, 0, 55, 31, 51, 27, 23, 35, 51, 39, 63, 11, 35, 11, 50, 55, 0, 22, 63, 63, 55, 50, 52, 52, 63, 60, 63, 63, 26, 31, 22, 0, 63, 31, 31, 58, 60, 60, 63, 26, 63, 31, 58, 51, 63, 63, 0, 57, 63, 58, 58, 63, 63, 58, 57, 63, 27, 27, 63, 31, 57, 0, 29, 58, 57, 60, 57, 24, 57, 31, 23, 23, 55, 31, 63, 29, 0, 55, 52, 52, 29, 29, 57, 31, 50, 35, 50, 58, 58, 58, 55, 0, 50, 38, 63, 42, 42, 46, 50, 51, 52, 60, 58, 57, 52, 50, 0, 52, 60, 56, 57, 63, 52, 39, 52, 60, 63, 60, 52, 38, 52, 0, 60, 44, 44, 46, 63, 63, 63, 63, 63, 57, 29, 63, 60, 60, 0, 60, 57, 63, 26, 11, 60, 26, 58, 24, 29, 42, 56, 44, 60, 0, 40, 14, 58, 35, 63, 63, 57, 57, 57, 42, 57, 44, 57, 40, 0, 11, 31, 11, 63, 31, 63, 31, 31, 46, 63, 46, 63, 14, 11, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
