import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6462 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1531432875 : Nat) + (1823826314 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1531432875 : Nat) + (1823826314 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1531432875 : Nat) + (1823826314 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1531432875 : Nat) + (1823826314 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([40, 45, 22, 28, 46, 53, 48, 58, 33, 5, 39, 15, 27, 0] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 44, 60, 60, 44, 60, 56, 56, 41, 44, 47, 47, 57, 32, 44, 0, 63, 60, 47, 37, 60, 63, 41, 37, 47, 47, 63, 44, 60, 63, 0, 20, 54, 54, 54, 54, 54, 23, 54, 31, 31, 20, 60, 60, 20, 0, 60, 60, 60, 60, 60, 29, 63, 31, 31, 20, 44, 47, 54, 60, 0, 63, 60, 42, 47, 47, 47, 47, 63, 44, 60, 37, 54, 60, 63, 0, 49, 63, 49, 37, 37, 63, 63, 49, 56, 60, 54, 60, 60, 49, 0, 56, 49, 49, 54, 63, 57, 32, 56, 63, 54, 60, 42, 63, 56, 0, 57, 63, 63, 63, 26, 56, 41, 41, 54, 60, 47, 49, 49, 57, 0, 37, 37, 47, 57, 32, 44, 37, 23, 29, 47, 37, 49, 63, 37, 0, 37, 13, 31, 4, 47, 47, 54, 63, 47, 37, 54, 63, 37, 37, 0, 47, 63, 38, 47, 47, 31, 31, 47, 63, 63, 63, 47, 13, 47, 0, 31, 13, 57, 63, 31, 31, 63, 63, 57, 26, 57, 31, 63, 31, 0, 26, 32, 44, 20, 20, 44, 49, 32, 56, 32, 4, 38, 13, 26, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
