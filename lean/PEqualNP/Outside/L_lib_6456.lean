import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6456 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2859611583 : Nat) + (3763857862 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2859611583 : Nat) + (3763857862 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2859611583 : Nat) + (3763857862 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2859611583 : Nat) + (3763857862 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([40, 43, 10, 3, 12, 33, 39, 34, 48, 22, 62, 45, 21, 27] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 42, 42, 42, 44, 41, 44, 42, 56, 60, 60, 44, 60, 59, 42, 0, 42, 35, 44, 41, 35, 42, 59, 59, 59, 41, 59, 59, 42, 42, 0, 11, 14, 42, 42, 42, 58, 30, 58, 44, 30, 26, 42, 35, 11, 0, 15, 35, 35, 35, 51, 23, 59, 41, 23, 19, 44, 44, 14, 15, 0, 44, 44, 44, 60, 30, 60, 44, 28, 30, 41, 41, 42, 35, 44, 0, 37, 35, 32, 55, 60, 41, 53, 59, 44, 35, 42, 35, 44, 37, 0, 35, 55, 55, 55, 37, 55, 59, 42, 42, 42, 35, 44, 35, 35, 0, 32, 18, 58, 44, 55, 59, 56, 59, 58, 51, 60, 32, 55, 32, 0, 18, 60, 60, 53, 59, 60, 59, 30, 23, 30, 55, 55, 18, 18, 0, 30, 60, 23, 30, 60, 59, 58, 59, 60, 60, 55, 58, 60, 30, 0, 60, 60, 59, 44, 41, 44, 41, 44, 41, 37, 44, 60, 60, 60, 0, 53, 59, 60, 59, 30, 23, 28, 53, 55, 55, 53, 23, 60, 53, 0, 23, 59, 59, 26, 19, 30, 59, 59, 59, 59, 30, 59, 59, 23, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
