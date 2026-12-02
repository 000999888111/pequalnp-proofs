import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6532 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4134210125 : Nat) + (1290723730 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((4134210125 : Nat) + (1290723730 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((4134210125 : Nat) + (1290723730 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((4134210125 : Nat) + (1290723730 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([36, 40, 33, 45, 39, 46, 0, 6, 11, 19, 53, 25, 26, 54, 59, 28] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 44, 37, 44, 38, 44, 32, 38, 44, 52, 52, 61, 60, 52, 63, 60, 44, 0, 41, 44, 44, 44, 32, 44, 43, 57, 61, 57, 56, 60, 57, 60, 37, 41, 0, 41, 37, 44, 32, 38, 43, 35, 37, 57, 57, 52, 57, 61, 44, 44, 41, 0, 37, 44, 44, 44, 43, 63, 61, 61, 63, 63, 63, 61, 38, 44, 37, 37, 0, 38, 38, 38, 43, 35, 37, 63, 63, 38, 63, 63, 44, 44, 44, 44, 38, 0, 44, 38, 43, 63, 63, 63, 42, 38, 63, 60, 32, 32, 32, 44, 38, 44, 0, 4, 10, 18, 52, 24, 24, 52, 57, 24, 38, 44, 38, 44, 38, 38, 4, 0, 15, 23, 52, 27, 18, 38, 63, 20, 44, 43, 43, 43, 43, 43, 10, 15, 0, 27, 63, 27, 27, 63, 43, 27, 52, 57, 35, 63, 35, 63, 18, 23, 27, 0, 23, 27, 27, 23, 27, 27, 52, 61, 37, 61, 37, 63, 52, 52, 63, 23, 0, 61, 63, 52, 63, 61, 61, 57, 57, 61, 63, 63, 24, 27, 27, 27, 61, 0, 27, 63, 57, 24, 60, 56, 57, 63, 63, 42, 24, 18, 27, 27, 63, 27, 0, 18, 27, 24, 52, 60, 52, 63, 38, 38, 52, 38, 63, 23, 52, 63, 18, 0, 63, 60, 63, 57, 57, 63, 63, 63, 57, 63, 43, 27, 63, 57, 27, 63, 0, 63, 60, 60, 61, 61, 63, 60, 24, 20, 27, 27, 61, 24, 24, 60, 63, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
