import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7142 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4222911508 : Nat) + (2273999215 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((4222911508 : Nat) + (2273999215 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((4222911508 : Nat) + (2273999215 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((4222911508 : Nat) + (2273999215 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([4, 10, 18, 15, 43, 58, 27, 30, 21, 24, 63, 37, 49, 32, 44, 38] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 14, 22, 14, 47, 62, 26, 22, 5, 16, 62, 36, 53, 36, 36, 36, 14, 0, 26, 14, 42, 42, 26, 26, 26, 26, 62, 47, 59, 42, 42, 42, 22, 26, 0, 26, 59, 50, 26, 26, 22, 26, 62, 54, 50, 50, 62, 54, 14, 14, 26, 0, 47, 62, 11, 14, 13, 26, 47, 47, 61, 47, 47, 47, 47, 42, 59, 47, 0, 59, 59, 62, 61, 59, 59, 47, 59, 42, 47, 47, 62, 42, 50, 62, 59, 0, 59, 62, 62, 26, 62, 62, 59, 50, 62, 62, 26, 26, 26, 11, 59, 59, 0, 26, 19, 26, 59, 61, 59, 59, 62, 62, 22, 26, 26, 14, 62, 62, 26, 0, 22, 26, 62, 62, 62, 62, 62, 62, 5, 26, 22, 13, 61, 62, 19, 22, 0, 17, 61, 53, 53, 53, 61, 54, 16, 26, 26, 26, 59, 26, 26, 26, 17, 0, 62, 61, 48, 48, 60, 62, 62, 62, 62, 47, 59, 62, 59, 62, 61, 62, 0, 61, 61, 62, 62, 62, 36, 47, 54, 47, 47, 62, 61, 62, 53, 61, 61, 0, 53, 36, 36, 39, 53, 59, 50, 61, 59, 59, 59, 62, 53, 48, 61, 53, 0, 48, 61, 54, 36, 42, 50, 47, 42, 50, 59, 62, 53, 48, 62, 36, 48, 0, 36, 36, 36, 42, 62, 47, 47, 62, 62, 62, 61, 60, 62, 36, 61, 36, 0, 36, 36, 42, 54, 47, 47, 62, 62, 62, 54, 62, 62, 39, 54, 36, 36, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
