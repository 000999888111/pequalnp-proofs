import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6628 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2681727384 : Nat) + (3173577427 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2681727384 : Nat) + (3173577427 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2681727384 : Nat) + (3173577427 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2681727384 : Nat) + (3173577427 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 17 (fun j i => Nat.testBit (([8, 51, 53, 4, 32, 41, 13, 14, 3, 39, 44, 17, 28, 58, 18, 63, 23] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 57, 57, 12, 40, 40, 12, 12, 10, 43, 40, 9, 12, 42, 10, 62, 30, 57, 0, 55, 55, 50, 57, 57, 62, 35, 55, 62, 49, 62, 50, 50, 55, 55, 57, 55, 0, 52, 52, 57, 37, 62, 55, 55, 52, 49, 52, 62, 55, 55, 55, 12, 55, 52, 0, 0, 40, 12, 12, 6, 37, 12, 21, 12, 62, 6, 62, 21, 40, 50, 52, 0, 0, 40, 40, 42, 35, 37, 40, 49, 52, 50, 50, 62, 55, 40, 57, 57, 40, 40, 0, 9, 43, 43, 43, 40, 57, 57, 57, 57, 57, 57, 12, 57, 37, 12, 40, 9, 0, 12, 9, 37, 12, 29, 29, 62, 30, 29, 29, 12, 62, 62, 12, 42, 43, 12, 0, 10, 6, 12, 30, 30, 62, 30, 62, 30, 10, 35, 55, 6, 35, 43, 9, 10, 0, 35, 43, 19, 30, 50, 19, 55, 19, 43, 55, 55, 37, 37, 43, 37, 6, 35, 0, 37, 55, 62, 62, 55, 55, 55, 40, 62, 52, 12, 40, 40, 12, 12, 43, 37, 0, 57, 12, 62, 62, 62, 62, 9, 49, 49, 21, 49, 57, 29, 30, 19, 55, 57, 0, 29, 57, 19, 57, 21, 12, 62, 52, 12, 52, 57, 29, 30, 30, 62, 12, 29, 0, 62, 30, 62, 30, 42, 50, 62, 62, 50, 57, 62, 62, 50, 62, 62, 57, 62, 0, 50, 62, 62, 10, 50, 55, 6, 50, 57, 30, 30, 19, 55, 62, 19, 30, 50, 0, 62, 19, 62, 55, 55, 62, 62, 57, 29, 62, 55, 55, 62, 57, 62, 62, 62, 0, 55, 30, 55, 55, 21, 55, 57, 29, 30, 19, 55, 62, 21, 30, 62, 19, 55, 0] : List Nat).getD (j.val * 17 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
