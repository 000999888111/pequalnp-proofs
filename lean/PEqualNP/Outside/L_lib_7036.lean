import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7036 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1612166926 : Nat) + (4213816847 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1612166926 : Nat) + (4213816847 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1612166926 : Nat) + (4213816847 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1612166926 : Nat) + (4213816847 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([20, 17, 18, 30, 53, 29, 15, 44, 8, 56, 32, 3, 42, 51, 41] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 21, 22, 28, 52, 28, 31, 52, 28, 52, 52, 23, 58, 55, 52, 21, 0, 19, 31, 49, 25, 31, 52, 25, 49, 49, 19, 58, 49, 49, 22, 19, 0, 26, 55, 31, 31, 58, 26, 58, 50, 19, 58, 50, 58, 28, 31, 26, 0, 55, 31, 31, 46, 28, 58, 58, 31, 58, 58, 58, 52, 49, 55, 55, 0, 21, 55, 52, 52, 52, 52, 55, 58, 55, 49, 28, 25, 31, 31, 21, 0, 31, 28, 28, 28, 52, 31, 58, 55, 25, 31, 31, 31, 31, 55, 31, 0, 46, 14, 58, 46, 11, 46, 55, 11, 52, 52, 58, 46, 52, 28, 46, 0, 40, 40, 40, 46, 46, 58, 40, 28, 25, 26, 28, 52, 28, 14, 40, 0, 40, 40, 11, 40, 58, 40, 52, 49, 58, 58, 52, 28, 58, 40, 40, 0, 40, 58, 58, 58, 40, 52, 49, 50, 58, 52, 52, 46, 40, 40, 40, 0, 0, 40, 50, 40, 23, 19, 19, 31, 55, 31, 11, 46, 11, 58, 0, 0, 11, 19, 11, 58, 58, 58, 58, 58, 58, 46, 46, 40, 58, 40, 11, 0, 58, 40, 55, 49, 50, 58, 55, 55, 55, 58, 58, 58, 50, 19, 58, 0, 49, 52, 49, 58, 58, 49, 25, 11, 40, 40, 40, 40, 11, 40, 49, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
