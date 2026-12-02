import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6870 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3500600515 : Nat) + (2874908352 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3500600515 : Nat) + (2874908352 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3500600515 : Nat) + (2874908352 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3500600515 : Nat) + (2874908352 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([18, 44, 0, 13, 28, 17, 23, 51, 41, 56, 52, 61, 38, 47, 42, 14] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 62, 16, 29, 26, 19, 22, 50, 58, 58, 50, 62, 50, 62, 58, 26, 62, 0, 40, 45, 60, 60, 62, 62, 45, 60, 60, 60, 46, 46, 46, 46, 16, 40, 0, 12, 24, 16, 22, 50, 40, 40, 36, 60, 36, 46, 40, 12, 29, 45, 12, 0, 29, 29, 29, 55, 45, 60, 60, 45, 46, 45, 46, 12, 26, 60, 24, 29, 0, 29, 29, 62, 60, 60, 60, 60, 62, 62, 62, 12, 19, 60, 16, 29, 29, 0, 19, 19, 33, 25, 53, 53, 55, 55, 58, 29, 22, 62, 22, 29, 29, 19, 0, 55, 55, 62, 55, 55, 55, 55, 62, 22, 50, 62, 50, 55, 62, 19, 55, 0, 35, 58, 55, 55, 55, 55, 58, 62, 58, 45, 40, 45, 60, 33, 55, 35, 0, 40, 60, 45, 46, 45, 40, 46, 58, 60, 40, 60, 60, 25, 62, 58, 40, 0, 60, 60, 62, 62, 58, 62, 50, 60, 36, 60, 60, 53, 55, 55, 60, 60, 0, 60, 36, 62, 62, 62, 62, 60, 60, 45, 60, 53, 55, 55, 45, 60, 60, 0, 62, 45, 62, 62, 50, 46, 36, 46, 62, 55, 55, 55, 46, 62, 36, 62, 0, 46, 46, 46, 62, 46, 46, 45, 62, 55, 55, 55, 45, 62, 62, 45, 46, 0, 46, 46, 58, 46, 40, 46, 62, 58, 62, 58, 40, 58, 62, 62, 46, 46, 0, 46, 26, 46, 12, 12, 12, 29, 22, 62, 46, 62, 62, 62, 46, 46, 46, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
