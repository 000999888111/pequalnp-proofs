import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6556 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2656899045 : Nat) + (1885480336 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2656899045 : Nat) + (1885480336 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2656899045 : Nat) + (1885480336 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2656899045 : Nat) + (1885480336 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([36, 5, 39, 31, 45, 49, 19, 6, 54, 60, 20, 0, 40, 9] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 37, 38, 63, 44, 52, 55, 38, 52, 52, 52, 32, 44, 44, 37, 0, 37, 29, 37, 37, 23, 4, 55, 52, 21, 4, 44, 13, 38, 37, 0, 63, 47, 55, 55, 38, 55, 63, 55, 38, 47, 47, 63, 29, 63, 0, 63, 63, 23, 30, 63, 63, 30, 30, 63, 29, 44, 37, 47, 63, 0, 57, 63, 47, 63, 44, 52, 44, 44, 41, 52, 37, 55, 63, 57, 0, 51, 55, 55, 57, 52, 48, 57, 57, 55, 23, 55, 23, 63, 51, 0, 23, 55, 63, 23, 17, 59, 17, 38, 4, 38, 30, 47, 55, 23, 0, 38, 52, 4, 4, 46, 15, 52, 55, 55, 63, 63, 55, 55, 38, 0, 52, 52, 52, 58, 63, 52, 52, 63, 63, 44, 57, 63, 52, 52, 0, 52, 56, 56, 57, 52, 21, 55, 30, 52, 52, 23, 4, 52, 52, 0, 4, 56, 29, 32, 4, 38, 30, 44, 48, 17, 4, 52, 56, 4, 0, 32, 1, 44, 44, 47, 63, 44, 57, 59, 46, 58, 56, 56, 32, 0, 41, 44, 13, 47, 29, 41, 57, 17, 15, 63, 57, 29, 1, 41, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
