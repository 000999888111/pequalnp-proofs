import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6790 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3583474694 : Nat) + (2411243838 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3583474694 : Nat) + (2411243838 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3583474694 : Nat) + (2411243838 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3583474694 : Nat) + (2411243838 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([40, 11, 17, 13, 33, 34, 18, 36, 20, 14, 47, 51, 57, 23] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 42, 49, 44, 41, 42, 50, 44, 60, 46, 46, 50, 41, 62, 42, 0, 27, 15, 41, 42, 27, 46, 29, 15, 15, 27, 41, 27, 49, 27, 0, 29, 49, 50, 19, 49, 21, 29, 61, 49, 49, 21, 44, 15, 29, 0, 41, 46, 29, 44, 29, 15, 15, 61, 61, 29, 41, 41, 49, 41, 0, 32, 50, 32, 49, 46, 41, 49, 49, 49, 42, 42, 50, 46, 32, 0, 50, 38, 54, 46, 46, 50, 50, 54, 50, 27, 19, 29, 50, 50, 0, 54, 22, 22, 62, 50, 50, 22, 44, 46, 49, 44, 32, 38, 54, 0, 4, 46, 46, 54, 61, 54, 60, 29, 21, 29, 49, 54, 22, 4, 0, 22, 62, 54, 61, 22, 46, 15, 29, 15, 46, 46, 22, 46, 22, 0, 46, 62, 62, 22, 46, 15, 61, 15, 41, 46, 62, 46, 62, 46, 0, 39, 61, 39, 50, 27, 49, 61, 49, 50, 50, 54, 54, 62, 39, 0, 49, 19, 41, 41, 49, 61, 49, 50, 50, 61, 61, 62, 61, 49, 0, 61, 62, 27, 21, 29, 49, 54, 22, 54, 22, 22, 39, 19, 61, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
