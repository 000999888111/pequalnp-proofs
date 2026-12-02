import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6354 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2177891452 : Nat) + (2422584483 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2177891452 : Nat) + (2422584483 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2177891452 : Nat) + (2422584483 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2177891452 : Nat) + (2422584483 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([24, 42, 53, 33, 60, 17, 48, 54, 23, 3, 39, 63, 5, 6] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 58, 61, 57, 56, 25, 56, 62, 30, 27, 62, 62, 29, 30, 58, 0, 62, 43, 62, 59, 58, 62, 62, 43, 46, 62, 46, 46, 61, 62, 0, 49, 61, 49, 52, 55, 55, 55, 55, 61, 21, 55, 57, 43, 49, 0, 61, 49, 49, 55, 55, 35, 35, 61, 1, 38, 56, 62, 61, 61, 0, 61, 56, 62, 62, 62, 62, 62, 61, 62, 25, 59, 49, 49, 61, 0, 49, 55, 21, 1, 55, 61, 21, 21, 56, 58, 52, 49, 56, 49, 0, 52, 55, 51, 55, 62, 52, 52, 62, 62, 55, 55, 62, 55, 52, 0, 55, 55, 55, 62, 55, 38, 30, 62, 55, 55, 62, 21, 55, 55, 0, 7, 55, 55, 21, 7, 27, 43, 55, 35, 62, 1, 51, 55, 7, 0, 35, 59, 7, 7, 62, 46, 55, 35, 62, 55, 55, 55, 55, 35, 0, 55, 7, 38, 62, 62, 61, 61, 62, 61, 62, 62, 55, 59, 55, 0, 61, 62, 29, 46, 21, 1, 61, 21, 52, 55, 21, 7, 7, 61, 0, 7, 30, 46, 55, 38, 62, 21, 52, 38, 7, 7, 38, 62, 7, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
