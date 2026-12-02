import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6688 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((207854369 : Nat) + (2124077887 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((207854369 : Nat) + (2124077887 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((207854369 : Nat) + (2124077887 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((207854369 : Nat) + (2124077887 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([22, 55, 16, 21, 61, 52, 12, 37, 34, 46, 15, 9, 49, 26] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 54, 20, 23, 63, 54, 30, 54, 54, 54, 31, 31, 54, 30, 54, 0, 54, 53, 63, 54, 63, 53, 54, 63, 63, 63, 53, 63, 20, 54, 0, 20, 56, 48, 28, 53, 50, 56, 31, 25, 48, 24, 23, 53, 20, 0, 53, 53, 29, 53, 54, 63, 31, 29, 53, 31, 63, 63, 56, 53, 0, 53, 45, 53, 63, 63, 63, 45, 53, 63, 54, 54, 48, 53, 53, 0, 28, 53, 54, 54, 63, 56, 53, 56, 30, 63, 28, 29, 45, 28, 0, 45, 42, 14, 14, 13, 56, 30, 54, 53, 53, 53, 53, 53, 45, 0, 39, 45, 45, 45, 53, 63, 54, 54, 50, 54, 63, 54, 42, 39, 0, 42, 42, 42, 50, 50, 54, 63, 56, 63, 63, 54, 14, 45, 42, 0, 14, 45, 63, 42, 31, 63, 31, 31, 63, 63, 14, 45, 42, 14, 0, 13, 63, 31, 31, 63, 25, 29, 45, 56, 13, 45, 42, 45, 13, 0, 25, 25, 54, 53, 48, 53, 53, 53, 56, 53, 50, 63, 63, 25, 0, 56, 30, 63, 24, 31, 63, 56, 30, 63, 50, 42, 31, 25, 56, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
