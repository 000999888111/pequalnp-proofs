import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7162 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((658967806 : Nat) + (1807115402 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((658967806 : Nat) + (1807115402 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((658967806 : Nat) + (1807115402 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((658967806 : Nat) + (1807115402 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([49, 35, 26, 56, 29, 22, 11, 5, 55, 42, 62, 59, 52, 50, 45] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 51, 58, 48, 21, 54, 51, 37, 51, 58, 63, 51, 48, 51, 41, 51, 0, 58, 58, 63, 54, 43, 37, 51, 43, 63, 51, 54, 51, 47, 58, 58, 0, 58, 31, 30, 27, 31, 63, 58, 58, 58, 60, 58, 63, 48, 58, 58, 0, 60, 60, 58, 60, 63, 58, 60, 58, 60, 58, 60, 21, 63, 31, 60, 0, 31, 31, 21, 63, 63, 63, 63, 60, 63, 13, 54, 54, 30, 60, 31, 0, 31, 23, 54, 58, 54, 63, 54, 54, 63, 51, 43, 27, 58, 31, 31, 0, 15, 63, 43, 63, 43, 63, 58, 47, 37, 37, 31, 60, 21, 23, 15, 0, 37, 47, 63, 63, 37, 54, 37, 51, 51, 63, 63, 63, 54, 63, 37, 0, 63, 63, 63, 54, 54, 63, 58, 43, 58, 58, 63, 58, 43, 47, 63, 0, 58, 58, 60, 58, 47, 63, 63, 58, 60, 63, 54, 63, 63, 63, 58, 0, 63, 60, 58, 63, 51, 51, 58, 58, 63, 63, 43, 63, 63, 58, 63, 0, 63, 58, 63, 48, 54, 60, 60, 60, 54, 63, 37, 54, 60, 60, 63, 0, 54, 60, 51, 51, 58, 58, 63, 54, 58, 54, 54, 58, 58, 58, 54, 0, 63, 41, 47, 63, 60, 13, 63, 47, 37, 63, 47, 63, 63, 60, 63, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
