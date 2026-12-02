import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6888 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2132184434 : Nat) + (1115159819 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2132184434 : Nat) + (1115159819 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2132184434 : Nat) + (1115159819 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2132184434 : Nat) + (1115159819 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([27, 42, 54, 32, 30, 17, 53, 45, 29, 20, 15, 35, 18, 5, 6] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 59, 63, 59, 31, 19, 63, 63, 31, 31, 31, 59, 19, 31, 31, 59, 0, 58, 34, 58, 59, 63, 41, 63, 60, 14, 34, 58, 41, 38, 63, 58, 0, 38, 22, 55, 55, 63, 63, 22, 63, 55, 22, 55, 38, 59, 34, 38, 0, 60, 16, 37, 41, 61, 36, 41, 34, 34, 37, 38, 31, 58, 22, 60, 0, 31, 63, 63, 31, 22, 31, 63, 22, 31, 22, 19, 59, 55, 16, 31, 0, 21, 61, 21, 21, 31, 51, 19, 21, 23, 63, 63, 55, 37, 63, 21, 0, 61, 61, 21, 63, 55, 55, 37, 55, 63, 41, 63, 41, 63, 61, 61, 0, 61, 61, 13, 41, 63, 37, 39, 31, 63, 63, 61, 31, 21, 61, 61, 0, 21, 31, 63, 31, 21, 31, 31, 60, 22, 36, 22, 21, 21, 61, 21, 0, 31, 55, 22, 21, 22, 31, 14, 63, 41, 31, 31, 63, 13, 31, 31, 0, 39, 31, 13, 14, 59, 34, 55, 34, 63, 51, 55, 41, 63, 55, 39, 0, 51, 39, 39, 19, 58, 22, 34, 22, 19, 55, 63, 31, 22, 31, 51, 0, 23, 22, 31, 41, 55, 37, 31, 21, 37, 37, 21, 21, 13, 39, 23, 0, 7, 31, 38, 38, 38, 22, 23, 55, 39, 31, 22, 14, 39, 22, 7, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
