import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6920 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1779257003 : Nat) + (1540416060 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1779257003 : Nat) + (1540416060 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1779257003 : Nat) + (1540416060 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1779257003 : Nat) + (1540416060 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([29, 34, 55, 0, 18, 7, 37, 47, 10, 30, 52, 56, 59, 9] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 63, 63, 28, 31, 31, 61, 63, 31, 31, 61, 61, 63, 13, 63, 0, 51, 32, 50, 39, 39, 43, 42, 58, 50, 58, 58, 43, 63, 51, 0, 53, 51, 39, 53, 63, 63, 63, 53, 63, 63, 63, 28, 32, 53, 0, 2, 6, 33, 44, 8, 28, 48, 48, 58, 8, 31, 50, 51, 2, 0, 23, 53, 63, 26, 26, 50, 58, 58, 26, 31, 39, 39, 6, 23, 0, 39, 39, 15, 31, 53, 63, 63, 15, 61, 39, 53, 33, 53, 39, 0, 39, 44, 63, 53, 61, 63, 33, 63, 43, 63, 44, 63, 39, 39, 0, 43, 63, 63, 63, 63, 43, 31, 42, 63, 8, 26, 15, 44, 43, 0, 26, 58, 58, 58, 8, 31, 58, 63, 28, 26, 31, 63, 63, 26, 0, 28, 58, 63, 31, 61, 50, 53, 48, 50, 53, 53, 63, 58, 28, 0, 48, 63, 61, 61, 58, 63, 48, 58, 63, 61, 63, 58, 58, 48, 0, 58, 40, 63, 58, 63, 58, 58, 63, 63, 63, 58, 63, 63, 58, 0, 43, 13, 43, 63, 8, 26, 15, 33, 43, 8, 31, 61, 40, 43, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
