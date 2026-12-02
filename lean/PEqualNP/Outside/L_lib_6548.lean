import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6548 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4222188791 : Nat) + (106303408 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((4222188791 : Nat) + (106303408 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((4222188791 : Nat) + (106303408 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((4222188791 : Nat) + (106303408 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([49, 16, 1, 36, 39, 54, 58, 40, 11, 2, 19, 21, 25, 12] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 48, 33, 53, 55, 55, 59, 56, 59, 51, 51, 53, 17, 61, 48, 0, 17, 48, 55, 48, 56, 56, 26, 18, 18, 20, 17, 20, 33, 17, 0, 33, 35, 55, 59, 33, 9, 3, 17, 17, 17, 9, 53, 48, 33, 0, 38, 38, 62, 44, 47, 38, 55, 53, 61, 44, 55, 55, 35, 38, 0, 55, 63, 47, 47, 38, 55, 55, 63, 47, 55, 48, 55, 38, 55, 0, 62, 62, 63, 38, 55, 55, 63, 62, 59, 56, 59, 62, 63, 62, 0, 56, 59, 34, 59, 63, 59, 62, 56, 56, 33, 44, 47, 62, 56, 0, 9, 34, 59, 61, 56, 44, 59, 26, 9, 47, 47, 63, 59, 9, 0, 3, 3, 17, 9, 15, 51, 18, 3, 38, 38, 38, 34, 34, 3, 0, 18, 22, 26, 8, 51, 18, 17, 55, 55, 55, 59, 59, 3, 18, 0, 17, 17, 26, 53, 20, 17, 53, 55, 55, 63, 61, 17, 22, 17, 0, 17, 20, 17, 17, 17, 61, 63, 63, 59, 56, 9, 26, 17, 17, 0, 9, 61, 20, 9, 44, 47, 62, 62, 44, 15, 8, 26, 20, 9, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
