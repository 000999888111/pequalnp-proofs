import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6544 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((794279601 : Nat) + (3334256528 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((794279601 : Nat) + (3334256528 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((794279601 : Nat) + (3334256528 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((794279601 : Nat) + (3334256528 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([51, 53, 62, 0, 22, 17, 29, 57, 36, 5, 39, 45, 42, 27] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 49, 59, 49, 54, 49, 61, 59, 54, 49, 35, 61, 59, 59, 49, 0, 61, 49, 54, 49, 61, 61, 37, 37, 37, 61, 61, 61, 59, 61, 0, 60, 54, 61, 61, 61, 60, 61, 54, 61, 46, 59, 49, 49, 60, 0, 6, 1, 28, 56, 32, 1, 38, 37, 34, 19, 54, 54, 54, 6, 0, 23, 31, 61, 54, 23, 54, 61, 54, 31, 49, 49, 61, 1, 23, 0, 21, 49, 49, 21, 49, 61, 59, 19, 61, 61, 61, 28, 31, 21, 0, 61, 61, 21, 61, 61, 61, 31, 59, 61, 61, 56, 61, 49, 61, 0, 61, 61, 61, 61, 59, 59, 54, 37, 60, 32, 54, 49, 61, 61, 0, 37, 38, 37, 46, 61, 49, 37, 61, 1, 23, 21, 21, 61, 37, 0, 37, 37, 46, 31, 35, 37, 54, 38, 54, 49, 61, 61, 38, 37, 0, 37, 46, 59, 61, 61, 61, 37, 61, 61, 61, 61, 37, 37, 37, 0, 46, 61, 59, 61, 46, 34, 54, 59, 61, 59, 46, 46, 46, 46, 0, 59, 59, 61, 59, 19, 31, 19, 31, 59, 61, 31, 59, 61, 59, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
