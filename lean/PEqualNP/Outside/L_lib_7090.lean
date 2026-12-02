import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7090 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2669111290 : Nat) + (1180453595 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2669111290 : Nat) + (1180453595 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2669111290 : Nat) + (1180453595 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2669111290 : Nat) + (1180453595 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([31, 32, 43, 51, 57, 13, 3, 17, 28, 8, 18, 4, 14, 62] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 63, 63, 63, 63, 29, 23, 29, 30, 30, 30, 30, 30, 63, 63, 0, 42, 49, 56, 45, 34, 49, 60, 40, 48, 0, 44, 60, 63, 42, 0, 59, 59, 47, 11, 59, 63, 42, 59, 47, 47, 63, 63, 49, 59, 0, 59, 63, 19, 49, 63, 59, 19, 55, 63, 63, 63, 56, 59, 59, 0, 61, 59, 49, 61, 56, 59, 61, 63, 63, 29, 45, 47, 63, 61, 0, 15, 29, 29, 12, 30, 12, 15, 63, 23, 34, 11, 19, 59, 15, 0, 19, 30, 11, 19, 2, 15, 63, 29, 49, 59, 49, 49, 29, 19, 0, 29, 0, 19, 21, 30, 63, 30, 60, 63, 63, 61, 29, 30, 29, 0, 12, 30, 12, 30, 60, 30, 40, 42, 59, 56, 12, 11, 0, 12, 0, 2, 12, 12, 60, 30, 48, 59, 19, 59, 30, 19, 19, 30, 2, 0, 22, 30, 30, 30, 0, 47, 55, 61, 12, 2, 21, 12, 12, 22, 0, 12, 60, 30, 44, 47, 63, 63, 15, 15, 30, 30, 12, 30, 12, 0, 30, 63, 60, 63, 63, 63, 63, 63, 63, 60, 60, 30, 60, 30, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
