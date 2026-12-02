import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6984 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((164805622 : Nat) + (3854346246 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((164805622 : Nat) + (3854346246 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((164805622 : Nat) + (3854346246 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((164805622 : Nat) + (3854346246 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([17, 33, 27, 2, 43, 56, 50, 62, 45, 8, 5, 20, 53, 23] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 49, 25, 19, 59, 57, 49, 60, 57, 25, 21, 21, 49, 21, 49, 0, 59, 35, 41, 57, 49, 60, 41, 41, 37, 49, 49, 49, 25, 59, 0, 26, 59, 59, 59, 59, 59, 26, 31, 31, 59, 31, 19, 35, 26, 0, 42, 48, 18, 54, 46, 10, 3, 18, 54, 19, 59, 41, 59, 42, 0, 59, 59, 59, 41, 42, 41, 60, 59, 59, 57, 57, 59, 48, 59, 0, 48, 60, 60, 40, 60, 60, 60, 60, 49, 49, 59, 18, 59, 48, 0, 54, 60, 48, 54, 54, 54, 54, 60, 60, 59, 54, 59, 60, 54, 0, 60, 60, 60, 60, 60, 54, 57, 41, 59, 46, 41, 60, 60, 60, 0, 44, 37, 60, 37, 39, 25, 41, 26, 10, 42, 40, 48, 60, 44, 0, 0, 28, 60, 31, 21, 37, 31, 3, 41, 60, 54, 60, 37, 0, 0, 21, 37, 21, 21, 49, 31, 18, 60, 60, 54, 60, 60, 28, 21, 0, 21, 21, 49, 49, 59, 54, 59, 60, 54, 60, 37, 60, 37, 21, 0, 21, 21, 49, 31, 19, 59, 60, 54, 54, 39, 31, 21, 21, 21, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
