import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7002 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3050067497 : Nat) + (1306770785 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3050067497 : Nat) + (1306770785 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3050067497 : Nat) + (1306770785 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3050067497 : Nat) + (1306770785 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([9, 0, 3, 5, 38, 62, 14, 28, 31, 44, 47, 59, 48, 53, 26, 22] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 8, 11, 13, 46, 63, 15, 25, 27, 41, 41, 57, 57, 61, 27, 30, 8, 0, 2, 4, 36, 60, 8, 20, 30, 36, 46, 57, 16, 52, 16, 20, 11, 2, 0, 7, 39, 63, 15, 30, 27, 46, 39, 51, 51, 51, 27, 7, 13, 4, 7, 0, 39, 63, 15, 21, 21, 36, 39, 63, 52, 21, 30, 21, 46, 36, 39, 39, 0, 46, 46, 60, 63, 46, 46, 63, 52, 52, 50, 6, 63, 60, 63, 63, 46, 0, 46, 60, 63, 60, 63, 63, 60, 63, 30, 30, 15, 8, 15, 15, 46, 46, 0, 30, 30, 46, 46, 63, 60, 63, 30, 30, 25, 20, 30, 21, 60, 60, 30, 0, 30, 60, 63, 63, 60, 61, 30, 30, 27, 30, 27, 21, 63, 63, 30, 30, 0, 63, 63, 63, 63, 63, 30, 30, 41, 36, 46, 36, 46, 60, 46, 60, 63, 0, 46, 63, 60, 61, 60, 60, 41, 46, 39, 39, 46, 63, 46, 63, 63, 46, 0, 63, 63, 63, 63, 63, 57, 57, 51, 63, 63, 63, 63, 63, 63, 63, 63, 0, 57, 63, 27, 63, 57, 16, 51, 52, 52, 60, 60, 60, 63, 60, 63, 57, 0, 52, 50, 52, 61, 52, 51, 21, 52, 63, 63, 61, 63, 61, 63, 63, 52, 0, 63, 52, 27, 16, 27, 30, 50, 30, 30, 30, 30, 60, 63, 27, 50, 63, 0, 30, 30, 20, 7, 21, 6, 30, 30, 30, 30, 60, 63, 63, 52, 52, 30, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
