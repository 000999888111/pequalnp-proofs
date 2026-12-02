import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6512 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3682191599 : Nat) + (2726432219 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3682191599 : Nat) + (2726432219 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3682191599 : Nat) + (2726432219 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3682191599 : Nat) + (2726432219 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([21, 42, 49, 61, 55, 25, 32, 16, 38, 2, 35, 19, 22, 31] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 62, 53, 53, 53, 29, 53, 17, 54, 23, 53, 23, 23, 29, 62, 0, 59, 62, 62, 59, 34, 58, 46, 34, 34, 59, 62, 62, 53, 59, 0, 53, 53, 17, 48, 48, 54, 51, 51, 51, 54, 59, 53, 62, 53, 0, 53, 29, 60, 60, 62, 62, 59, 59, 62, 29, 53, 62, 53, 53, 0, 59, 54, 54, 54, 54, 51, 51, 54, 23, 29, 59, 17, 29, 59, 0, 56, 17, 62, 26, 59, 17, 29, 29, 53, 34, 48, 60, 54, 56, 0, 48, 34, 34, 34, 51, 54, 62, 17, 58, 48, 60, 54, 17, 48, 0, 54, 18, 51, 18, 18, 29, 54, 46, 54, 62, 54, 62, 34, 54, 0, 34, 34, 54, 54, 62, 23, 34, 51, 62, 54, 26, 34, 18, 34, 0, 34, 18, 18, 26, 53, 34, 51, 59, 51, 59, 34, 51, 34, 34, 0, 51, 54, 59, 23, 59, 51, 59, 51, 17, 51, 18, 54, 18, 51, 0, 23, 23, 23, 62, 54, 62, 54, 29, 54, 18, 54, 18, 54, 23, 0, 23, 29, 62, 59, 29, 23, 29, 62, 29, 62, 26, 59, 23, 23, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
