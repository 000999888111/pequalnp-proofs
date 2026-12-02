import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6588 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2145894833 : Nat) + (34061668 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2145894833 : Nat) + (34061668 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2145894833 : Nat) + (34061668 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2145894833 : Nat) + (34061668 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([38, 4, 37, 44, 42, 47, 14, 7, 8, 50, 22, 27, 28, 17] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 36, 39, 46, 46, 46, 46, 39, 46, 54, 54, 63, 62, 55, 36, 0, 36, 36, 46, 46, 12, 6, 12, 54, 20, 31, 20, 20, 39, 36, 0, 36, 46, 39, 46, 39, 41, 55, 55, 63, 61, 53, 46, 36, 36, 0, 46, 46, 46, 46, 12, 62, 62, 63, 60, 61, 46, 46, 46, 46, 0, 46, 46, 46, 10, 58, 62, 59, 62, 59, 46, 46, 39, 46, 46, 0, 46, 39, 46, 63, 63, 63, 63, 63, 46, 12, 46, 46, 46, 46, 0, 6, 12, 62, 6, 31, 12, 31, 39, 6, 39, 46, 46, 39, 6, 0, 13, 55, 6, 31, 31, 19, 46, 12, 41, 12, 10, 46, 12, 13, 0, 58, 20, 11, 12, 9, 54, 54, 55, 62, 58, 63, 62, 55, 58, 0, 54, 59, 62, 51, 54, 20, 55, 62, 62, 63, 6, 6, 20, 54, 0, 31, 20, 20, 63, 31, 63, 63, 59, 63, 31, 31, 11, 59, 31, 0, 31, 19, 62, 20, 61, 60, 62, 63, 12, 31, 12, 62, 20, 31, 0, 20, 55, 20, 53, 61, 59, 63, 31, 19, 9, 51, 20, 19, 20, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
