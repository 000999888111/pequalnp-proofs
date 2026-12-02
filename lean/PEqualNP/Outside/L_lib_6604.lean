import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6604 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2900192703 : Nat) + (528677220 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2900192703 : Nat) + (528677220 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2900192703 : Nat) + (528677220 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2900192703 : Nat) + (528677220 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([49, 55, 14, 38, 29, 37, 47, 60, 8, 4, 7, 22, 58, 11] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 53, 63, 54, 61, 53, 63, 61, 48, 53, 53, 54, 51, 51, 53, 0, 63, 54, 63, 53, 63, 63, 63, 54, 39, 54, 63, 63, 63, 63, 0, 6, 30, 39, 15, 62, 12, 12, 15, 30, 62, 15, 54, 54, 6, 0, 63, 39, 39, 62, 42, 36, 39, 54, 62, 42, 61, 63, 30, 63, 0, 61, 63, 61, 28, 28, 21, 30, 63, 25, 53, 53, 39, 39, 61, 0, 39, 61, 41, 36, 39, 54, 63, 41, 63, 63, 15, 39, 63, 39, 0, 63, 42, 39, 39, 63, 63, 15, 61, 63, 62, 62, 61, 61, 63, 0, 28, 52, 63, 62, 62, 63, 48, 63, 12, 42, 28, 41, 42, 28, 0, 12, 15, 30, 42, 9, 53, 54, 12, 36, 28, 36, 39, 52, 12, 0, 6, 6, 62, 15, 53, 39, 15, 39, 21, 39, 39, 63, 15, 6, 0, 6, 63, 15, 54, 54, 30, 54, 30, 54, 63, 62, 30, 6, 6, 0, 62, 30, 51, 63, 62, 62, 63, 63, 63, 62, 42, 62, 63, 62, 0, 42, 51, 63, 15, 42, 25, 41, 15, 63, 9, 15, 15, 30, 42, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
