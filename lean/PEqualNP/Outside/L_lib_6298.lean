import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6298 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1799606701 : Nat) + (4259815531 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1799606701 : Nat) + (4259815531 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1799606701 : Nat) + (4259815531 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1799606701 : Nat) + (4259815531 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([38, 2, 35, 7, 14, 22, 8, 27, 29, 32, 17, 37, 47, 55, 50, 60] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 34, 39, 39, 46, 6, 46, 51, 52, 36, 52, 39, 46, 39, 34, 52, 34, 0, 34, 6, 10, 18, 10, 26, 31, 34, 19, 39, 46, 51, 34, 52, 39, 34, 0, 39, 46, 51, 43, 51, 57, 34, 51, 39, 43, 51, 51, 57, 39, 6, 39, 0, 6, 23, 13, 31, 31, 39, 23, 39, 39, 39, 51, 52, 46, 10, 46, 6, 0, 6, 10, 31, 31, 46, 31, 46, 46, 46, 46, 46, 6, 18, 51, 23, 6, 0, 28, 31, 31, 52, 23, 52, 46, 23, 18, 52, 46, 10, 43, 13, 10, 28, 0, 26, 28, 40, 9, 44, 46, 57, 42, 44, 51, 26, 51, 31, 31, 31, 26, 0, 31, 57, 19, 57, 43, 51, 51, 57, 52, 31, 57, 31, 31, 31, 28, 31, 0, 57, 21, 21, 31, 31, 57, 28, 36, 34, 34, 39, 46, 52, 40, 57, 57, 0, 1, 36, 46, 52, 34, 52, 52, 19, 51, 23, 31, 23, 9, 19, 21, 1, 0, 21, 57, 51, 51, 57, 39, 39, 39, 39, 46, 52, 44, 57, 21, 36, 21, 0, 39, 39, 52, 52, 46, 46, 43, 39, 46, 46, 46, 43, 31, 46, 57, 39, 0, 39, 51, 46, 39, 51, 51, 39, 46, 23, 57, 51, 31, 52, 51, 39, 39, 0, 51, 52, 34, 34, 51, 51, 46, 18, 42, 51, 57, 34, 51, 52, 51, 51, 0, 52, 52, 52, 57, 52, 46, 52, 44, 57, 28, 52, 57, 52, 46, 52, 52, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
