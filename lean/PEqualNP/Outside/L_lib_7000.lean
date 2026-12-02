import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7000 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1329299947 : Nat) + (3035309498 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1329299947 : Nat) + (3035309498 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1329299947 : Nat) + (3035309498 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1329299947 : Nat) + (3035309498 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([6, 15, 30, 36, 54, 58, 40, 60, 45, 63, 48, 20, 0, 25, 5, 51] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 14, 22, 38, 38, 62, 46, 62, 47, 62, 52, 22, 4, 31, 4, 50, 14, 0, 31, 47, 62, 62, 47, 62, 47, 47, 62, 31, 14, 31, 13, 59, 22, 31, 0, 62, 62, 62, 62, 62, 62, 62, 62, 28, 28, 31, 31, 62, 38, 47, 62, 0, 52, 62, 44, 52, 44, 62, 52, 52, 32, 57, 4, 52, 38, 62, 62, 52, 0, 62, 62, 62, 62, 62, 52, 52, 52, 62, 52, 50, 62, 62, 62, 62, 62, 0, 56, 62, 62, 62, 56, 62, 56, 59, 62, 59, 46, 47, 62, 44, 62, 56, 0, 56, 44, 62, 56, 56, 32, 57, 44, 59, 62, 62, 62, 52, 62, 62, 56, 0, 44, 62, 56, 52, 56, 57, 52, 62, 47, 47, 62, 44, 62, 62, 44, 44, 0, 47, 57, 52, 44, 57, 13, 59, 62, 47, 62, 62, 62, 62, 62, 62, 47, 0, 62, 62, 62, 59, 47, 59, 52, 62, 62, 52, 52, 56, 56, 56, 57, 62, 0, 52, 32, 57, 52, 50, 22, 31, 28, 52, 52, 62, 56, 52, 52, 62, 52, 0, 4, 29, 4, 52, 4, 14, 28, 32, 52, 56, 32, 56, 44, 62, 32, 4, 0, 9, 4, 50, 31, 31, 31, 57, 62, 59, 57, 57, 57, 59, 57, 29, 9, 0, 29, 59, 4, 13, 31, 4, 52, 62, 44, 52, 13, 47, 52, 4, 4, 29, 0, 23, 50, 59, 62, 52, 50, 59, 59, 62, 59, 59, 50, 52, 50, 59, 23, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
