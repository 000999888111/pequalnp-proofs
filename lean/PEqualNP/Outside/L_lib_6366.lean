import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6366 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((982225649 : Nat) + (3656556417 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((982225649 : Nat) + (3656556417 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((982225649 : Nat) + (3656556417 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((982225649 : Nat) + (3656556417 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([9, 29, 16, 32, 42, 49, 27, 56, 12, 5, 15, 23, 52, 63] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 13, 24, 33, 11, 57, 11, 57, 13, 13, 13, 31, 61, 61, 13, 0, 24, 61, 61, 61, 31, 61, 13, 21, 31, 31, 61, 61, 24, 24, 0, 48, 58, 48, 26, 48, 24, 21, 31, 22, 48, 61, 33, 61, 48, 0, 34, 48, 58, 48, 36, 37, 46, 51, 48, 61, 11, 61, 58, 34, 0, 58, 58, 58, 46, 46, 46, 58, 58, 58, 57, 61, 48, 48, 58, 0, 57, 57, 61, 37, 61, 51, 48, 61, 11, 31, 26, 58, 58, 57, 0, 58, 31, 31, 31, 31, 61, 31, 57, 61, 48, 48, 58, 57, 58, 0, 24, 61, 61, 61, 48, 61, 13, 13, 24, 36, 46, 61, 31, 24, 0, 13, 14, 31, 36, 61, 13, 21, 21, 37, 46, 37, 31, 61, 13, 0, 13, 21, 37, 61, 13, 31, 31, 46, 46, 61, 31, 61, 14, 13, 0, 31, 61, 31, 31, 31, 22, 51, 58, 51, 31, 61, 31, 21, 31, 0, 22, 31, 61, 61, 48, 48, 58, 48, 61, 48, 36, 37, 61, 22, 0, 61, 61, 61, 61, 61, 58, 61, 31, 61, 61, 61, 31, 31, 61, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
