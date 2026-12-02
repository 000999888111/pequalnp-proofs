import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7302 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3360462153 : Nat) + (1875344378 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3360462153 : Nat) + (1875344378 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3360462153 : Nat) + (1875344378 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3360462153 : Nat) + (1875344378 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([0, 10, 15, 3, 27, 12, 6, 18, 55, 30, 46, 37, 43, 61, 49, 58] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 2, 14, 2, 26, 4, 4, 16, 53, 28, 42, 32, 42, 60, 32, 42, 2, 0, 14, 11, 26, 14, 14, 26, 63, 26, 42, 47, 42, 63, 51, 42, 14, 14, 0, 11, 11, 14, 14, 26, 63, 14, 47, 47, 47, 63, 63, 63, 2, 11, 11, 0, 11, 14, 7, 2, 51, 26, 47, 7, 11, 63, 51, 51, 26, 26, 11, 11, 0, 29, 26, 26, 63, 26, 63, 63, 11, 63, 51, 26, 4, 14, 14, 14, 29, 0, 14, 28, 63, 28, 14, 13, 47, 60, 60, 60, 4, 14, 14, 7, 26, 14, 0, 2, 23, 14, 14, 7, 47, 63, 53, 42, 16, 26, 26, 2, 26, 28, 2, 0, 51, 26, 42, 53, 51, 63, 51, 26, 53, 63, 63, 51, 63, 63, 23, 51, 0, 63, 63, 53, 63, 63, 53, 63, 28, 26, 14, 26, 26, 28, 14, 26, 63, 0, 14, 63, 63, 63, 63, 26, 42, 42, 47, 47, 63, 14, 14, 42, 63, 14, 0, 47, 47, 63, 63, 42, 32, 47, 47, 7, 63, 13, 7, 53, 53, 63, 47, 0, 47, 53, 53, 63, 42, 42, 47, 11, 11, 47, 47, 51, 63, 63, 47, 47, 0, 63, 51, 42, 60, 63, 63, 63, 63, 60, 63, 63, 63, 63, 63, 53, 63, 0, 53, 63, 32, 51, 63, 51, 51, 60, 53, 51, 53, 63, 63, 53, 51, 53, 0, 51, 42, 42, 63, 51, 26, 60, 42, 26, 63, 26, 42, 63, 42, 63, 51, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
