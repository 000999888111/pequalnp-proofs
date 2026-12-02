import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6636 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1665071542 : Nat) + (1669780807 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1665071542 : Nat) + (1669780807 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1665071542 : Nat) + (1669780807 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1665071542 : Nat) + (1669780807 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([55, 11, 7, 19, 2, 20, 1, 32, 38, 47, 30, 12, 61, 24] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 63, 39, 51, 54, 54, 53, 54, 54, 63, 63, 63, 63, 63, 63, 0, 3, 27, 10, 31, 9, 43, 43, 43, 31, 10, 63, 27, 39, 3, 0, 23, 6, 23, 3, 39, 39, 39, 31, 6, 63, 31, 51, 27, 23, 0, 3, 23, 3, 51, 54, 63, 31, 31, 63, 27, 54, 10, 6, 3, 0, 22, 3, 0, 6, 43, 26, 10, 63, 26, 54, 31, 23, 23, 22, 0, 16, 52, 54, 63, 28, 28, 60, 28, 53, 9, 3, 3, 3, 16, 0, 0, 39, 45, 31, 9, 53, 16, 54, 43, 39, 51, 0, 52, 0, 0, 36, 45, 60, 36, 60, 48, 54, 43, 39, 54, 6, 54, 39, 36, 0, 39, 54, 36, 63, 60, 63, 43, 39, 63, 43, 63, 45, 45, 39, 0, 63, 45, 63, 63, 63, 31, 31, 31, 26, 28, 31, 60, 54, 63, 0, 28, 63, 28, 63, 10, 6, 31, 10, 28, 9, 36, 36, 45, 28, 0, 60, 28, 63, 63, 63, 63, 63, 60, 53, 60, 63, 63, 63, 60, 0, 60, 63, 27, 31, 27, 26, 28, 16, 48, 60, 63, 28, 28, 60, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
