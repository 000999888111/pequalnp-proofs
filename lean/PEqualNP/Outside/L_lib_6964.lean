import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6964 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1377692739 : Nat) + (3199924691 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1377692739 : Nat) + (3199924691 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1377692739 : Nat) + (3199924691 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1377692739 : Nat) + (3199924691 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([25, 58, 19, 16, 1, 30, 6, 40, 10, 43, 39, 13, 49, 52] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 56, 27, 24, 17, 31, 31, 56, 27, 41, 41, 29, 17, 56, 56, 0, 50, 56, 56, 62, 62, 56, 42, 42, 62, 62, 56, 62, 27, 50, 0, 17, 17, 31, 23, 56, 27, 35, 35, 31, 17, 54, 24, 56, 17, 0, 17, 26, 22, 56, 26, 56, 54, 29, 48, 48, 17, 56, 17, 17, 0, 31, 7, 41, 9, 41, 37, 9, 17, 48, 31, 62, 31, 26, 31, 0, 22, 62, 26, 62, 62, 31, 62, 62, 31, 62, 23, 22, 7, 22, 0, 42, 2, 42, 7, 12, 54, 54, 56, 56, 56, 56, 41, 62, 42, 0, 42, 42, 42, 41, 56, 56, 27, 42, 27, 26, 9, 26, 2, 42, 0, 42, 42, 12, 56, 62, 41, 42, 35, 56, 41, 62, 42, 42, 42, 0, 35, 41, 41, 62, 41, 62, 35, 54, 37, 62, 7, 42, 42, 35, 0, 37, 37, 54, 29, 62, 31, 29, 9, 31, 12, 41, 12, 41, 37, 0, 41, 37, 17, 56, 17, 48, 17, 62, 54, 56, 56, 41, 37, 41, 0, 48, 56, 62, 54, 48, 48, 62, 54, 56, 62, 62, 54, 37, 48, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
