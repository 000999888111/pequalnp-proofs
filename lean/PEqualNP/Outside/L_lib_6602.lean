import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6602 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2693743085 : Nat) + (1335530813 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2693743085 : Nat) + (1335530813 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2693743085 : Nat) + (1335530813 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2693743085 : Nat) + (1335530813 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([47, 14, 29, 52, 37, 62, 44, 8, 42, 55, 35, 7, 16, 49] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 46, 63, 63, 45, 63, 46, 46, 46, 63, 43, 39, 63, 63, 46, 0, 30, 60, 46, 46, 46, 12, 46, 63, 46, 15, 30, 63, 63, 30, 0, 61, 61, 63, 61, 28, 63, 63, 63, 21, 28, 61, 63, 60, 61, 0, 53, 60, 60, 60, 60, 54, 54, 54, 48, 53, 45, 46, 61, 53, 0, 63, 45, 45, 46, 53, 39, 39, 53, 53, 63, 46, 63, 60, 63, 0, 60, 60, 46, 63, 63, 63, 60, 63, 46, 46, 61, 60, 45, 60, 0, 12, 46, 63, 46, 46, 60, 61, 46, 12, 28, 60, 45, 60, 12, 0, 10, 63, 43, 15, 24, 48, 46, 46, 63, 60, 46, 46, 46, 10, 0, 63, 43, 46, 50, 50, 63, 63, 63, 54, 53, 63, 63, 63, 63, 0, 39, 39, 54, 53, 43, 46, 63, 54, 39, 63, 46, 43, 43, 39, 0, 39, 50, 33, 39, 15, 21, 54, 39, 63, 46, 15, 46, 39, 39, 0, 22, 53, 63, 30, 28, 48, 53, 60, 60, 24, 50, 54, 50, 22, 0, 48, 63, 63, 61, 53, 53, 63, 61, 48, 50, 53, 33, 53, 48, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
