import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6536 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3746152921 : Nat) + (3421480278 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3746152921 : Nat) + (3421480278 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3746152921 : Nat) + (3421480278 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3746152921 : Nat) + (3421480278 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([33, 45, 53, 19, 7, 36, 34, 22, 63, 28, 0, 40, 48, 25] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 41, 37, 35, 39, 37, 35, 52, 61, 61, 32, 41, 32, 41, 41, 0, 61, 61, 39, 44, 46, 61, 61, 61, 44, 44, 61, 61, 37, 61, 0, 23, 39, 52, 52, 52, 61, 61, 52, 61, 52, 61, 35, 61, 23, 0, 23, 52, 35, 23, 23, 29, 18, 58, 18, 17, 39, 39, 39, 23, 0, 39, 39, 23, 39, 29, 5, 46, 52, 29, 37, 44, 52, 52, 39, 0, 32, 52, 61, 60, 32, 44, 52, 61, 35, 46, 52, 35, 39, 32, 0, 18, 58, 60, 32, 32, 32, 58, 52, 61, 52, 23, 23, 52, 18, 0, 23, 20, 20, 60, 52, 29, 61, 61, 61, 23, 39, 61, 58, 23, 0, 61, 61, 61, 61, 61, 61, 61, 61, 29, 29, 60, 60, 20, 61, 0, 20, 60, 60, 29, 32, 44, 52, 18, 5, 32, 32, 20, 61, 20, 0, 32, 32, 17, 41, 44, 61, 58, 46, 44, 32, 60, 61, 60, 32, 0, 32, 41, 32, 61, 52, 18, 52, 52, 32, 52, 61, 60, 32, 32, 0, 17, 41, 61, 61, 17, 29, 61, 58, 29, 61, 29, 17, 41, 17, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
