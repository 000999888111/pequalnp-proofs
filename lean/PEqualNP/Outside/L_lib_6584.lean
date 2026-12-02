import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6584 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3080273906 : Nat) + (940410207 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3080273906 : Nat) + (940410207 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3080273906 : Nat) + (940410207 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3080273906 : Nat) + (940410207 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([47, 59, 19, 31, 60, 7, 1, 11, 26, 25, 20, 35, 48, 40, 36] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 63, 63, 63, 63, 39, 45, 43, 63, 63, 63, 43, 63, 46, 46, 63, 0, 27, 63, 63, 63, 57, 43, 58, 57, 63, 43, 58, 58, 63, 63, 27, 0, 27, 63, 3, 17, 27, 27, 27, 22, 3, 49, 58, 55, 63, 63, 27, 0, 63, 15, 27, 27, 30, 27, 30, 63, 63, 63, 63, 63, 63, 63, 63, 0, 63, 57, 63, 62, 57, 52, 63, 56, 56, 52, 39, 63, 3, 15, 63, 0, 3, 15, 30, 27, 22, 39, 55, 46, 39, 45, 57, 17, 27, 57, 3, 0, 3, 27, 17, 21, 3, 49, 41, 37, 43, 43, 27, 27, 63, 15, 3, 0, 27, 27, 30, 43, 58, 43, 46, 63, 58, 27, 30, 62, 30, 27, 27, 0, 27, 30, 58, 58, 58, 62, 63, 57, 27, 27, 57, 27, 17, 27, 27, 0, 21, 57, 57, 57, 57, 63, 63, 22, 30, 52, 22, 21, 30, 30, 21, 0, 55, 52, 56, 52, 43, 43, 3, 63, 63, 39, 3, 43, 58, 57, 55, 0, 49, 43, 39, 63, 58, 49, 63, 56, 55, 49, 58, 58, 57, 52, 49, 0, 56, 52, 46, 58, 58, 63, 56, 46, 41, 43, 58, 57, 56, 43, 56, 0, 44, 46, 63, 55, 63, 52, 39, 37, 46, 62, 57, 52, 39, 52, 44, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
