import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6320 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3910473479 : Nat) + (2178250518 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3910473479 : Nat) + (2178250518 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3910473479 : Nat) + (2178250518 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3910473479 : Nat) + (2178250518 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([27, 29, 30, 63, 36, 12, 45, 46, 33, 20, 54, 56, 0, 34] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 25, 26, 59, 62, 28, 61, 62, 59, 28, 62, 59, 26, 59, 25, 0, 28, 61, 61, 28, 61, 62, 61, 28, 62, 61, 28, 62, 26, 28, 0, 62, 62, 28, 62, 62, 62, 28, 62, 62, 28, 62, 59, 61, 62, 0, 62, 62, 61, 62, 61, 62, 62, 62, 62, 62, 62, 61, 62, 62, 0, 4, 37, 38, 37, 4, 38, 60, 32, 38, 28, 28, 28, 62, 4, 0, 13, 14, 37, 28, 62, 60, 4, 38, 61, 61, 62, 61, 37, 13, 0, 47, 37, 61, 62, 61, 37, 47, 62, 62, 62, 62, 38, 14, 47, 0, 47, 62, 62, 62, 38, 38, 59, 61, 62, 61, 37, 37, 37, 47, 0, 53, 53, 57, 32, 35, 28, 28, 28, 62, 4, 28, 61, 62, 53, 0, 22, 60, 4, 38, 62, 62, 62, 62, 38, 62, 62, 62, 53, 22, 0, 62, 38, 38, 59, 61, 62, 62, 60, 60, 61, 62, 57, 60, 62, 0, 32, 58, 26, 28, 28, 62, 32, 4, 37, 38, 32, 4, 38, 32, 0, 32, 59, 62, 62, 62, 38, 38, 47, 38, 35, 38, 38, 58, 32, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
