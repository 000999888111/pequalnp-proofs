import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6300 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4876318 : Nat) + (3220461385 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((4876318 : Nat) + (3220461385 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((4876318 : Nat) + (3220461385 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((4876318 : Nat) + (3220461385 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([4, 13, 2, 11, 35, 14, 22, 38, 32, 50, 1, 41, 42, 59, 60, 55] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 12, 6, 15, 39, 12, 20, 36, 36, 48, 5, 45, 36, 62, 36, 39, 12, 0, 15, 15, 47, 15, 31, 47, 45, 62, 9, 45, 47, 47, 45, 47, 6, 15, 0, 10, 34, 10, 18, 34, 34, 34, 0, 43, 34, 51, 62, 51, 15, 15, 10, 0, 43, 15, 31, 47, 43, 51, 9, 43, 43, 43, 62, 51, 39, 47, 34, 43, 0, 47, 51, 39, 34, 51, 33, 43, 43, 51, 62, 51, 12, 15, 10, 15, 47, 0, 30, 6, 36, 62, 15, 47, 10, 62, 62, 62, 20, 31, 18, 31, 51, 30, 0, 6, 48, 18, 23, 62, 62, 62, 62, 23, 36, 47, 34, 47, 39, 6, 6, 0, 36, 34, 39, 47, 34, 62, 62, 39, 36, 45, 34, 43, 34, 36, 48, 36, 0, 48, 33, 33, 34, 51, 48, 51, 48, 62, 34, 51, 51, 62, 18, 34, 48, 0, 51, 51, 34, 51, 62, 51, 5, 9, 0, 9, 33, 15, 23, 39, 33, 51, 0, 33, 43, 51, 49, 51, 45, 45, 43, 43, 43, 47, 62, 47, 33, 51, 33, 0, 43, 43, 45, 51, 36, 47, 34, 43, 43, 10, 62, 34, 34, 34, 43, 43, 0, 43, 62, 62, 62, 47, 51, 43, 51, 62, 62, 62, 51, 51, 51, 43, 43, 0, 62, 51, 36, 45, 62, 62, 62, 62, 62, 62, 48, 62, 49, 45, 62, 62, 0, 62, 39, 47, 51, 51, 51, 62, 23, 39, 51, 51, 51, 51, 62, 51, 62, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
