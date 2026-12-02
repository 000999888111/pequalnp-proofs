import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6742 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2350110342 : Nat) + (1790811920 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2350110342 : Nat) + (1790811920 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2350110342 : Nat) + (1790811920 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2350110342 : Nat) + (1790811920 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([62, 2, 7, 14, 26, 31, 47, 9, 17, 42, 44, 20, 50, 55, 59, 61] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 6, 6, 30, 30, 30, 46, 8, 18, 46, 46, 22, 54, 54, 58, 60, 6, 0, 3, 6, 18, 3, 3, 0, 0, 34, 0, 0, 18, 3, 3, 0, 6, 3, 0, 6, 3, 23, 39, 3, 3, 3, 4, 4, 3, 23, 3, 5, 30, 6, 6, 0, 30, 30, 46, 8, 0, 46, 46, 4, 6, 6, 11, 13, 30, 18, 3, 30, 0, 30, 11, 8, 18, 58, 8, 18, 18, 18, 58, 24, 30, 3, 23, 30, 30, 0, 63, 11, 19, 11, 13, 21, 18, 23, 63, 29, 46, 3, 39, 46, 11, 63, 0, 11, 3, 46, 45, 4, 34, 39, 63, 45, 8, 0, 3, 8, 8, 11, 11, 0, 25, 8, 8, 0, 0, 3, 11, 13, 18, 0, 3, 0, 18, 19, 3, 25, 0, 0, 0, 21, 18, 19, 19, 21, 46, 34, 3, 46, 58, 11, 46, 8, 0, 0, 46, 0, 34, 34, 58, 45, 46, 0, 4, 46, 8, 13, 45, 8, 0, 46, 0, 4, 32, 37, 45, 45, 22, 0, 4, 4, 18, 21, 4, 0, 21, 0, 4, 0, 18, 21, 18, 21, 54, 18, 3, 6, 18, 18, 34, 0, 18, 34, 32, 18, 0, 54, 58, 49, 54, 3, 23, 6, 18, 23, 39, 3, 19, 34, 37, 21, 54, 0, 63, 63, 58, 3, 3, 11, 58, 63, 63, 11, 19, 58, 45, 18, 58, 63, 0, 63, 60, 0, 5, 13, 24, 29, 45, 13, 21, 45, 45, 21, 49, 63, 63, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
