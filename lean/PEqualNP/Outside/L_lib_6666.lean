import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6666 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2610915379 : Nat) + (379391952 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2610915379 : Nat) + (379391952 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2610915379 : Nat) + (379391952 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2610915379 : Nat) + (379391952 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([14, 13, 11, 31, 39, 40, 58, 51, 57, 36, 60, 48, 24, 0] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 15, 15, 30, 47, 46, 62, 63, 63, 46, 62, 62, 30, 12, 15, 0, 15, 29, 47, 45, 63, 63, 61, 45, 61, 61, 29, 12, 15, 15, 0, 15, 47, 10, 59, 59, 59, 47, 63, 59, 26, 10, 30, 29, 15, 0, 63, 63, 63, 63, 63, 63, 63, 63, 30, 30, 47, 47, 47, 63, 0, 47, 63, 35, 63, 37, 63, 54, 63, 37, 46, 45, 10, 63, 47, 0, 56, 59, 56, 44, 56, 56, 56, 32, 62, 63, 59, 63, 63, 56, 0, 59, 59, 62, 62, 56, 56, 56, 63, 63, 59, 63, 35, 59, 59, 0, 59, 54, 63, 49, 59, 49, 63, 61, 59, 63, 63, 56, 59, 59, 0, 61, 61, 56, 56, 56, 46, 45, 47, 63, 37, 44, 62, 54, 61, 0, 44, 32, 56, 32, 62, 61, 63, 63, 63, 56, 62, 63, 61, 44, 0, 56, 56, 56, 62, 61, 59, 63, 54, 56, 56, 49, 56, 32, 56, 0, 56, 32, 30, 29, 26, 30, 63, 56, 56, 59, 56, 56, 56, 56, 0, 8, 12, 12, 10, 30, 37, 32, 56, 49, 56, 32, 56, 32, 8, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
