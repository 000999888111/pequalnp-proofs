import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6522 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2092860412 : Nat) + (2405112441 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2092860412 : Nat) + (2405112441 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2092860412 : Nat) + (2405112441 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2092860412 : Nat) + (2405112441 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([8, 15, 44, 63, 30, 29, 32, 54, 37, 6, 41, 35, 18, 23, 49, 58] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 14, 40, 62, 24, 25, 40, 62, 45, 14, 40, 42, 24, 31, 40, 42, 14, 0, 47, 47, 31, 31, 47, 62, 47, 14, 47, 47, 31, 31, 61, 62, 40, 47, 0, 62, 62, 61, 40, 62, 45, 46, 45, 47, 62, 62, 61, 62, 62, 47, 62, 0, 62, 61, 62, 62, 61, 62, 61, 55, 62, 55, 61, 62, 24, 31, 62, 62, 0, 31, 62, 62, 62, 22, 62, 62, 22, 31, 62, 62, 25, 31, 61, 61, 31, 0, 61, 62, 61, 31, 61, 61, 31, 31, 61, 62, 40, 47, 40, 62, 62, 61, 0, 50, 33, 34, 40, 34, 50, 55, 33, 50, 62, 62, 62, 62, 62, 62, 50, 0, 55, 22, 62, 55, 50, 55, 55, 62, 45, 47, 45, 61, 62, 61, 33, 55, 0, 39, 45, 39, 55, 55, 53, 62, 14, 14, 46, 62, 22, 31, 34, 22, 39, 0, 47, 39, 22, 22, 55, 62, 40, 47, 45, 61, 62, 61, 40, 62, 45, 47, 0, 33, 50, 61, 33, 42, 42, 47, 47, 55, 62, 61, 34, 55, 39, 39, 33, 0, 50, 55, 33, 50, 24, 31, 62, 62, 22, 31, 50, 50, 55, 22, 50, 50, 0, 22, 50, 50, 31, 31, 62, 55, 31, 31, 55, 55, 55, 22, 61, 55, 22, 0, 55, 62, 40, 61, 61, 61, 62, 61, 33, 55, 53, 55, 33, 33, 50, 55, 0, 50, 42, 62, 62, 62, 62, 62, 50, 62, 62, 62, 42, 50, 50, 62, 50, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
