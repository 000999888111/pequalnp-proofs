import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6304 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1005992009 : Nat) + (2377283250 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1005992009 : Nat) + (2377283250 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1005992009 : Nat) + (2377283250 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1005992009 : Nat) + (2377283250 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([0, 3, 6, 18, 27, 63, 39, 23, 52, 56, 42, 41, 49, 44, 28] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 2, 4, 16, 26, 62, 38, 19, 48, 48, 40, 40, 48, 40, 16, 2, 0, 7, 19, 19, 51, 35, 19, 54, 57, 43, 43, 51, 47, 31, 4, 7, 0, 2, 31, 62, 38, 7, 54, 62, 38, 47, 54, 38, 30, 16, 19, 2, 0, 26, 62, 54, 19, 54, 50, 50, 57, 51, 62, 30, 26, 19, 31, 26, 0, 31, 51, 31, 62, 57, 43, 57, 57, 62, 31, 62, 51, 62, 62, 31, 0, 47, 31, 62, 62, 62, 61, 61, 62, 62, 38, 35, 38, 54, 51, 47, 0, 7, 54, 62, 47, 47, 51, 47, 62, 19, 19, 7, 19, 31, 31, 7, 0, 54, 62, 62, 61, 51, 62, 31, 48, 54, 54, 54, 62, 62, 54, 54, 0, 60, 62, 61, 48, 60, 60, 48, 57, 62, 50, 57, 62, 62, 62, 60, 0, 40, 57, 57, 60, 60, 40, 43, 38, 50, 43, 62, 47, 62, 62, 40, 0, 43, 57, 40, 62, 40, 43, 47, 57, 57, 61, 47, 61, 61, 57, 43, 0, 57, 40, 61, 48, 51, 54, 51, 57, 61, 51, 51, 48, 57, 57, 57, 0, 61, 61, 40, 47, 38, 62, 62, 62, 47, 62, 60, 60, 40, 40, 61, 0, 60, 16, 31, 30, 30, 31, 62, 62, 31, 60, 60, 62, 61, 61, 60, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
