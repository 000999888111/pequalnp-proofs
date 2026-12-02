import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6722 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((198300594 : Nat) + (3272767005 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((198300594 : Nat) + (3272767005 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((198300594 : Nat) + (3272767005 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((198300594 : Nat) + (3272767005 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([27, 35, 32, 42, 49, 56, 16, 52, 22, 62, 1, 7, 8, 41, 44] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 59, 59, 59, 59, 59, 26, 61, 31, 59, 19, 31, 26, 59, 61, 59, 0, 33, 43, 51, 59, 51, 55, 55, 59, 33, 39, 43, 43, 47, 59, 33, 0, 40, 48, 48, 48, 48, 54, 60, 33, 39, 40, 40, 40, 59, 43, 40, 0, 59, 58, 58, 60, 58, 58, 43, 47, 40, 43, 40, 59, 51, 48, 59, 0, 48, 48, 53, 55, 61, 33, 55, 48, 33, 61, 59, 59, 48, 58, 48, 0, 48, 60, 60, 60, 48, 61, 40, 40, 60, 26, 51, 48, 58, 48, 48, 0, 48, 18, 60, 17, 21, 0, 48, 60, 61, 55, 48, 60, 53, 60, 48, 0, 54, 60, 53, 55, 60, 61, 60, 31, 55, 54, 58, 55, 60, 18, 54, 0, 54, 21, 6, 30, 61, 60, 59, 59, 60, 58, 61, 60, 60, 60, 54, 0, 61, 55, 60, 61, 60, 19, 33, 33, 43, 33, 48, 17, 53, 21, 61, 0, 3, 0, 33, 40, 31, 39, 39, 47, 55, 61, 21, 55, 6, 55, 3, 0, 13, 47, 47, 26, 43, 40, 40, 48, 40, 0, 60, 30, 60, 0, 13, 0, 40, 40, 59, 43, 40, 43, 33, 40, 48, 61, 61, 61, 33, 47, 40, 0, 40, 61, 47, 40, 40, 61, 60, 60, 60, 60, 60, 40, 47, 40, 40, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
