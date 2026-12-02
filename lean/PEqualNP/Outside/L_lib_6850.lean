import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6850 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((781830004 : Nat) + (1287566575 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((781830004 : Nat) + (1287566575 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((781830004 : Nat) + (1287566575 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((781830004 : Nat) + (1287566575 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([16, 29, 9, 44, 52, 62, 4, 15, 23, 27, 32, 50, 10, 38, 49] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 28, 24, 60, 48, 60, 0, 31, 22, 24, 48, 48, 24, 54, 48, 28, 0, 13, 61, 61, 63, 28, 31, 31, 31, 61, 63, 31, 63, 61, 24, 13, 0, 41, 61, 63, 13, 13, 31, 11, 41, 57, 11, 46, 57, 60, 61, 41, 0, 60, 60, 36, 46, 63, 63, 40, 60, 46, 46, 61, 48, 61, 61, 60, 0, 60, 36, 63, 54, 63, 48, 54, 60, 54, 48, 60, 63, 63, 60, 60, 0, 60, 63, 63, 63, 60, 54, 46, 54, 63, 0, 28, 13, 36, 36, 60, 0, 13, 22, 31, 36, 54, 12, 36, 48, 31, 31, 13, 46, 63, 63, 13, 0, 31, 31, 46, 63, 11, 46, 63, 22, 31, 31, 63, 54, 63, 22, 31, 0, 31, 54, 54, 31, 54, 21, 24, 31, 11, 63, 63, 63, 31, 31, 31, 0, 57, 18, 11, 63, 57, 48, 61, 41, 40, 48, 60, 36, 46, 54, 57, 0, 48, 40, 36, 48, 48, 63, 57, 60, 54, 54, 54, 63, 54, 18, 48, 0, 18, 54, 48, 24, 31, 11, 46, 60, 46, 12, 11, 31, 11, 40, 18, 0, 46, 57, 54, 63, 46, 46, 54, 54, 36, 46, 54, 63, 36, 54, 46, 0, 54, 48, 61, 57, 61, 48, 63, 48, 63, 21, 57, 48, 48, 57, 54, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
