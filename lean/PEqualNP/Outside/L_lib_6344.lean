import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6344 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((730648010 : Nat) + (74219084 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((730648010 : Nat) + (74219084 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((730648010 : Nat) + (74219084 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((730648010 : Nat) + (74219084 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([53, 1, 29, 24, 23, 27, 41, 44, 18, 35, 58, 54, 10, 6] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 49, 61, 61, 55, 63, 61, 61, 55, 55, 63, 55, 63, 55, 49, 0, 21, 17, 21, 17, 33, 40, 17, 33, 59, 55, 9, 5, 61, 21, 0, 28, 31, 31, 61, 61, 31, 63, 63, 63, 31, 31, 61, 17, 28, 0, 31, 26, 57, 60, 26, 59, 56, 62, 26, 30, 55, 21, 31, 31, 0, 31, 63, 63, 22, 55, 63, 55, 31, 22, 63, 17, 31, 26, 31, 0, 59, 63, 26, 59, 59, 63, 26, 31, 61, 33, 61, 57, 63, 59, 0, 40, 59, 33, 59, 63, 40, 47, 61, 40, 61, 60, 63, 63, 40, 0, 62, 47, 62, 62, 40, 36, 55, 17, 31, 26, 22, 26, 59, 62, 0, 2, 26, 22, 26, 22, 55, 33, 63, 59, 55, 59, 33, 47, 2, 0, 59, 55, 2, 39, 63, 59, 63, 56, 63, 59, 59, 62, 26, 59, 0, 62, 26, 62, 55, 55, 63, 62, 55, 63, 63, 62, 22, 55, 62, 0, 62, 22, 63, 9, 31, 26, 31, 26, 40, 40, 26, 2, 26, 62, 0, 2, 55, 5, 31, 30, 22, 31, 47, 36, 22, 39, 62, 22, 2, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
