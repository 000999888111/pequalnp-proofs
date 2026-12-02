import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7278 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((548661347 : Nat) + (3045355413 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((548661347 : Nat) + (3045355413 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((548661347 : Nat) + (3045355413 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((548661347 : Nat) + (3045355413 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([6, 36, 39, 23, 46, 63, 60, 11, 50, 40, 45, 5, 0, 20] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 38, 38, 22, 38, 62, 62, 10, 54, 44, 47, 7, 4, 22, 38, 0, 38, 54, 44, 62, 52, 47, 54, 44, 44, 37, 4, 52, 38, 38, 0, 7, 47, 47, 62, 47, 54, 47, 47, 37, 38, 54, 22, 54, 7, 0, 62, 31, 62, 31, 54, 62, 53, 7, 22, 22, 38, 44, 47, 62, 0, 62, 62, 47, 62, 44, 47, 47, 44, 62, 62, 62, 47, 31, 62, 0, 62, 59, 62, 62, 47, 53, 62, 62, 62, 52, 62, 62, 62, 62, 0, 62, 62, 44, 44, 53, 52, 52, 10, 47, 47, 31, 47, 59, 62, 0, 59, 10, 47, 9, 10, 31, 54, 54, 54, 54, 62, 62, 62, 59, 0, 48, 62, 54, 48, 54, 44, 44, 47, 62, 44, 62, 44, 10, 48, 0, 44, 44, 8, 52, 47, 44, 47, 53, 47, 47, 44, 47, 62, 44, 0, 37, 44, 53, 7, 37, 37, 7, 47, 53, 53, 9, 54, 44, 37, 0, 4, 4, 4, 4, 38, 22, 44, 62, 52, 10, 48, 8, 44, 4, 0, 4, 22, 52, 54, 22, 62, 62, 52, 31, 54, 52, 53, 4, 4, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
