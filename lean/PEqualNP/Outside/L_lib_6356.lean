import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6356 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3076445619 : Nat) + (1822578833 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3076445619 : Nat) + (1822578833 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3076445619 : Nat) + (1822578833 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3076445619 : Nat) + (1822578833 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([43, 19, 22, 49, 55, 61, 31, 7, 1, 32, 58, 25, 8, 44] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 51, 63, 57, 63, 63, 63, 47, 41, 42, 42, 57, 42, 47, 51, 0, 23, 51, 51, 63, 27, 23, 3, 51, 51, 27, 27, 63, 63, 23, 0, 54, 54, 63, 30, 23, 23, 54, 54, 30, 30, 60, 57, 51, 54, 0, 51, 57, 63, 51, 33, 48, 57, 57, 57, 60, 63, 51, 54, 51, 0, 63, 63, 23, 51, 54, 63, 63, 63, 63, 63, 63, 63, 57, 63, 0, 63, 63, 57, 60, 63, 57, 60, 60, 63, 27, 30, 63, 63, 63, 0, 23, 27, 63, 63, 27, 30, 63, 47, 23, 23, 51, 23, 63, 23, 0, 3, 38, 63, 27, 13, 47, 41, 3, 23, 33, 51, 57, 27, 3, 0, 33, 57, 9, 9, 45, 42, 51, 54, 48, 54, 60, 63, 38, 33, 0, 56, 57, 40, 40, 42, 51, 54, 57, 63, 63, 63, 63, 57, 56, 0, 57, 56, 60, 57, 27, 30, 57, 63, 57, 27, 27, 9, 57, 57, 0, 9, 60, 42, 27, 30, 57, 63, 60, 30, 13, 9, 40, 56, 9, 0, 40, 47, 63, 60, 60, 63, 60, 63, 47, 45, 40, 60, 60, 40, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
