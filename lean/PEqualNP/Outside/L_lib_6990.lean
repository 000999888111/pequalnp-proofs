import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6990 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1989726444 : Nat) + (4254787389 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1989726444 : Nat) + (4254787389 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1989726444 : Nat) + (4254787389 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1989726444 : Nat) + (4254787389 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([61, 59, 56, 34, 46, 19, 6, 36, 26, 20, 12, 41, 5, 49, 25] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 57, 57, 57, 44, 57, 54, 53, 57, 53, 44, 57, 53, 57, 57, 57, 0, 57, 50, 43, 27, 54, 57, 27, 57, 57, 57, 57, 57, 57, 57, 57, 0, 50, 44, 57, 54, 48, 24, 48, 44, 57, 57, 57, 57, 57, 50, 50, 0, 38, 50, 38, 38, 50, 54, 44, 43, 39, 50, 57, 44, 43, 44, 38, 0, 54, 38, 44, 10, 54, 44, 44, 44, 57, 57, 57, 27, 57, 50, 54, 0, 22, 54, 27, 22, 31, 57, 21, 17, 27, 54, 54, 54, 38, 38, 22, 0, 38, 22, 22, 4, 44, 4, 54, 31, 53, 57, 48, 38, 44, 54, 38, 0, 54, 4, 44, 44, 4, 53, 57, 57, 27, 24, 50, 10, 27, 22, 54, 0, 24, 24, 57, 31, 57, 27, 53, 57, 48, 54, 54, 22, 22, 4, 24, 0, 4, 57, 21, 53, 24, 44, 57, 44, 44, 44, 31, 4, 44, 24, 4, 0, 44, 13, 57, 24, 57, 57, 57, 43, 44, 57, 44, 44, 57, 57, 44, 0, 33, 57, 57, 53, 57, 57, 39, 44, 21, 4, 4, 31, 21, 13, 33, 0, 53, 21, 57, 57, 57, 50, 57, 17, 54, 53, 57, 53, 57, 57, 53, 0, 57, 57, 57, 57, 57, 57, 27, 31, 57, 27, 24, 24, 57, 21, 57, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
