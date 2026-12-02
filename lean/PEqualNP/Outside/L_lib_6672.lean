import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6672 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3567753089 : Nat) + (2050766929 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3567753089 : Nat) + (2050766929 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3567753089 : Nat) + (2050766929 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3567753089 : Nat) + (2050766929 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([9, 10, 38, 32, 43, 51, 18, 17, 57, 45, 12, 52, 62, 31] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 11, 47, 41, 41, 49, 27, 25, 41, 41, 13, 56, 63, 29, 11, 0, 46, 42, 42, 58, 2, 27, 58, 47, 14, 58, 58, 27, 47, 46, 0, 34, 47, 55, 54, 55, 63, 47, 46, 54, 54, 63, 41, 42, 34, 0, 42, 49, 48, 49, 56, 41, 40, 48, 58, 63, 41, 42, 47, 42, 0, 35, 58, 49, 41, 47, 47, 63, 63, 63, 49, 58, 55, 49, 35, 0, 19, 49, 49, 63, 63, 55, 63, 63, 27, 2, 54, 48, 58, 19, 0, 19, 58, 63, 24, 54, 58, 27, 25, 27, 55, 49, 49, 49, 19, 0, 49, 49, 29, 49, 63, 29, 41, 58, 63, 56, 41, 49, 58, 49, 0, 41, 56, 56, 63, 63, 41, 47, 47, 41, 47, 63, 63, 49, 41, 0, 13, 37, 63, 63, 13, 14, 46, 40, 47, 63, 24, 29, 56, 13, 0, 20, 46, 29, 56, 58, 54, 48, 63, 55, 54, 49, 56, 37, 20, 0, 54, 63, 63, 58, 54, 58, 63, 63, 58, 63, 63, 63, 46, 54, 0, 63, 29, 27, 63, 63, 63, 63, 27, 29, 63, 63, 29, 63, 63, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
