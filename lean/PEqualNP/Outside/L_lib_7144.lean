import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7144 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1522073915 : Nat) + (2965842737 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1522073915 : Nat) + (2965842737 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1522073915 : Nat) + (2965842737 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1522073915 : Nat) + (2965842737 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([25, 30, 43, 49, 50, 60, 45, 63, 19, 1, 36, 8, 16, 21] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 31, 59, 57, 59, 57, 57, 59, 17, 17, 57, 24, 24, 29, 31, 0, 62, 62, 62, 62, 62, 62, 31, 31, 62, 26, 26, 31, 59, 62, 0, 59, 59, 62, 47, 59, 59, 35, 47, 42, 59, 59, 57, 62, 59, 0, 51, 57, 57, 59, 51, 33, 53, 57, 17, 53, 59, 62, 59, 51, 0, 62, 62, 62, 51, 51, 52, 58, 18, 53, 57, 62, 62, 57, 62, 0, 44, 62, 62, 57, 52, 56, 56, 53, 57, 62, 47, 57, 62, 44, 0, 47, 59, 33, 44, 44, 57, 53, 59, 62, 59, 59, 62, 62, 47, 0, 59, 59, 62, 62, 62, 53, 17, 31, 59, 51, 51, 62, 59, 59, 0, 17, 53, 26, 18, 17, 17, 31, 35, 33, 51, 57, 33, 59, 17, 0, 33, 9, 17, 17, 57, 62, 47, 53, 52, 52, 44, 62, 53, 33, 0, 44, 52, 53, 24, 26, 42, 57, 58, 56, 44, 62, 26, 9, 44, 0, 24, 29, 24, 26, 59, 17, 18, 56, 57, 62, 18, 17, 52, 24, 0, 17, 29, 31, 59, 53, 53, 53, 53, 53, 17, 17, 53, 29, 17, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
