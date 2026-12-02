import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6364 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3744874993 : Nat) + (764312538 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3744874993 : Nat) + (764312538 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3744874993 : Nat) + (764312538 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3744874993 : Nat) + (764312538 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([61, 0, 18, 21, 25, 28, 31, 56, 7, 14, 36, 55, 49, 41, 59] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 60, 63, 53, 57, 60, 63, 60, 63, 63, 60, 63, 57, 57, 63, 60, 0, 16, 16, 16, 16, 29, 48, 3, 12, 32, 54, 48, 32, 57, 63, 16, 0, 23, 19, 22, 23, 48, 23, 22, 54, 54, 48, 57, 19, 53, 16, 23, 0, 29, 29, 29, 60, 23, 29, 53, 53, 53, 57, 63, 57, 16, 19, 29, 0, 29, 29, 57, 29, 29, 60, 63, 57, 57, 57, 60, 16, 22, 29, 29, 0, 29, 60, 29, 12, 60, 63, 60, 60, 63, 63, 29, 23, 29, 29, 29, 0, 63, 23, 15, 63, 63, 63, 63, 63, 60, 48, 48, 60, 57, 60, 63, 0, 63, 62, 60, 63, 57, 57, 57, 63, 3, 23, 23, 29, 29, 23, 63, 0, 15, 37, 23, 53, 47, 63, 63, 12, 22, 29, 29, 12, 15, 62, 15, 0, 12, 63, 63, 47, 63, 60, 32, 54, 53, 60, 60, 63, 60, 37, 12, 0, 54, 53, 37, 63, 63, 54, 54, 53, 63, 63, 63, 63, 23, 63, 54, 0, 53, 63, 63, 57, 48, 48, 53, 57, 60, 63, 57, 53, 63, 53, 53, 0, 57, 57, 57, 32, 57, 57, 57, 60, 63, 57, 47, 47, 37, 63, 57, 0, 57, 63, 57, 19, 63, 57, 63, 63, 57, 63, 63, 63, 63, 57, 57, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
