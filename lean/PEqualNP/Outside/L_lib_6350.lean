import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6350 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1272228595 : Nat) + (928000971 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1272228595 : Nat) + (928000971 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1272228595 : Nat) + (928000971 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1272228595 : Nat) + (928000971 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([18, 30, 58, 23, 24, 27, 15, 38, 45, 60, 20, 35, 40, 0] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 26, 50, 19, 26, 26, 31, 50, 63, 62, 16, 51, 50, 16, 26, 0, 62, 31, 28, 31, 31, 62, 63, 62, 28, 63, 62, 28, 50, 62, 0, 63, 26, 59, 63, 62, 63, 62, 62, 59, 42, 50, 19, 31, 63, 0, 31, 31, 31, 55, 63, 63, 21, 55, 63, 21, 26, 28, 26, 31, 0, 26, 31, 62, 44, 28, 28, 59, 8, 16, 26, 31, 59, 31, 26, 0, 31, 63, 63, 63, 31, 59, 59, 26, 31, 31, 63, 31, 31, 31, 0, 47, 47, 63, 31, 47, 47, 14, 50, 62, 62, 55, 62, 63, 47, 0, 47, 62, 36, 34, 46, 36, 63, 63, 63, 63, 44, 63, 47, 47, 0, 44, 53, 47, 44, 44, 62, 62, 62, 63, 28, 63, 63, 62, 44, 0, 28, 63, 44, 48, 16, 28, 62, 21, 28, 31, 31, 36, 53, 28, 0, 55, 48, 16, 51, 63, 59, 55, 59, 59, 47, 34, 47, 63, 55, 0, 42, 34, 50, 62, 42, 63, 8, 59, 47, 46, 44, 44, 48, 42, 0, 8, 16, 28, 50, 21, 16, 26, 14, 36, 44, 48, 16, 34, 8, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
