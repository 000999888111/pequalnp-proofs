import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6516 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 17 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3185339168 : Nat) + (2524821878 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3185339168 : Nat) + (2524821878 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3185339168 : Nat) + (2524821878 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3185339168 : Nat) + (2524821878 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 18 (fun j i => Nat.testBit (([14, 57, 33, 5, 9, 40, 43, 63, 29, 24, 58, 51, 27, 34, 48, 53, 22, 60] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 62, 46, 15, 15, 46, 46, 62, 30, 30, 62, 62, 30, 46, 62, 62, 30, 62, 62, 0, 49, 61, 41, 56, 59, 61, 61, 56, 59, 59, 59, 59, 56, 61, 62, 61, 46, 49, 0, 1, 41, 41, 41, 61, 61, 56, 59, 49, 59, 35, 49, 49, 55, 61, 15, 61, 1, 0, 1, 41, 41, 61, 21, 25, 62, 55, 25, 39, 49, 21, 21, 61, 15, 41, 41, 1, 0, 41, 41, 61, 25, 25, 59, 59, 25, 42, 56, 61, 30, 61, 46, 56, 41, 41, 41, 0, 42, 62, 61, 56, 56, 59, 59, 42, 56, 61, 62, 56, 46, 59, 41, 41, 41, 42, 0, 59, 61, 59, 59, 59, 59, 42, 59, 61, 62, 62, 62, 61, 61, 61, 61, 62, 59, 0, 61, 62, 62, 59, 59, 62, 62, 61, 62, 62, 30, 61, 61, 21, 25, 61, 61, 61, 0, 25, 62, 61, 25, 62, 61, 61, 30, 61, 30, 56, 56, 25, 25, 56, 59, 62, 25, 0, 56, 59, 25, 56, 56, 61, 30, 56, 62, 59, 59, 62, 59, 56, 59, 62, 62, 56, 0, 59, 59, 42, 56, 62, 62, 62, 62, 59, 49, 55, 59, 59, 59, 59, 61, 59, 59, 0, 59, 35, 49, 55, 55, 62, 30, 59, 59, 25, 25, 59, 59, 59, 25, 25, 59, 59, 0, 59, 59, 61, 30, 62, 46, 59, 35, 39, 42, 42, 42, 62, 62, 56, 42, 35, 59, 0, 32, 55, 6, 62, 62, 56, 49, 49, 56, 56, 59, 62, 61, 56, 56, 49, 59, 32, 0, 49, 16, 56, 62, 61, 49, 21, 61, 61, 61, 61, 61, 61, 62, 55, 61, 55, 49, 0, 55, 61, 30, 62, 55, 21, 30, 62, 62, 62, 30, 30, 62, 55, 30, 6, 16, 55, 0, 62, 62, 61, 61, 61, 61, 56, 62, 62, 61, 56, 62, 62, 62, 62, 56, 61, 62, 0] : List Nat).getD (j.val * 18 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
