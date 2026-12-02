import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7068 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3732522226 : Nat) + (2398406546 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3732522226 : Nat) + (2398406546 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3732522226 : Nat) + (2398406546 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3732522226 : Nat) + (2398406546 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([16, 19, 1, 25, 41, 28, 36, 21, 54, 58, 6, 46, 31, 39] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 18, 17, 24, 56, 24, 48, 17, 48, 56, 18, 62, 29, 51, 18, 0, 17, 17, 51, 29, 51, 23, 51, 51, 23, 62, 23, 51, 17, 17, 0, 17, 9, 29, 37, 17, 51, 56, 3, 45, 29, 37, 24, 17, 17, 0, 9, 29, 61, 29, 62, 56, 29, 62, 29, 61, 56, 51, 9, 9, 0, 61, 45, 61, 62, 56, 45, 45, 61, 45, 24, 29, 29, 29, 61, 0, 60, 29, 62, 62, 12, 62, 29, 62, 48, 51, 37, 61, 45, 60, 0, 37, 38, 62, 38, 44, 62, 38, 17, 23, 17, 29, 61, 29, 37, 0, 23, 62, 23, 62, 29, 37, 48, 51, 51, 62, 62, 62, 38, 23, 0, 62, 38, 62, 62, 38, 56, 51, 56, 56, 56, 62, 62, 62, 62, 0, 62, 62, 62, 62, 18, 23, 3, 29, 45, 12, 38, 23, 38, 62, 0, 38, 23, 38, 62, 62, 45, 62, 45, 62, 44, 62, 62, 62, 38, 0, 62, 38, 29, 23, 29, 29, 61, 29, 62, 29, 62, 62, 23, 62, 0, 23, 51, 51, 37, 61, 45, 62, 38, 37, 38, 62, 38, 38, 23, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
