import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7114 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3314751459 : Nat) + (3546320402 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3314751459 : Nat) + (3546320402 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3314751459 : Nat) + (3546320402 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3314751459 : Nat) + (3546320402 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([36, 53, 6, 5, 12, 20, 17, 54, 23, 60, 57, 33, 42, 47, 24, 30] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 52, 38, 37, 44, 52, 52, 52, 55, 52, 61, 37, 46, 46, 52, 52, 52, 0, 55, 37, 61, 52, 49, 55, 55, 61, 61, 49, 61, 61, 61, 61, 38, 55, 0, 4, 14, 22, 22, 38, 22, 52, 61, 39, 46, 46, 28, 22, 37, 37, 4, 0, 13, 21, 21, 55, 21, 61, 61, 37, 46, 45, 29, 29, 44, 61, 14, 13, 0, 28, 29, 52, 29, 44, 61, 45, 46, 46, 28, 28, 52, 52, 22, 21, 28, 0, 21, 52, 22, 52, 61, 52, 58, 61, 28, 28, 52, 49, 22, 21, 29, 21, 0, 55, 21, 61, 49, 49, 59, 61, 25, 29, 52, 55, 38, 55, 52, 52, 55, 0, 55, 52, 61, 55, 58, 55, 58, 22, 55, 55, 22, 21, 29, 22, 21, 55, 0, 61, 61, 55, 59, 55, 29, 22, 52, 61, 52, 61, 44, 52, 61, 52, 61, 0, 61, 61, 58, 61, 28, 28, 61, 61, 61, 61, 61, 61, 49, 61, 61, 61, 0, 49, 59, 61, 25, 61, 37, 49, 39, 37, 45, 52, 49, 55, 55, 61, 49, 0, 40, 45, 49, 61, 46, 61, 46, 46, 46, 58, 59, 58, 59, 58, 59, 40, 0, 46, 58, 58, 46, 61, 46, 45, 46, 61, 61, 55, 55, 61, 61, 45, 46, 0, 61, 46, 52, 61, 28, 29, 28, 28, 25, 58, 29, 28, 25, 49, 58, 61, 0, 28, 52, 61, 22, 29, 28, 28, 29, 22, 22, 28, 61, 61, 58, 46, 28, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
