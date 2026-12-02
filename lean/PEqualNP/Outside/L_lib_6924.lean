import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6924 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3850197409 : Nat) + (1264122517 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3850197409 : Nat) + (1264122517 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3850197409 : Nat) + (1264122517 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3850197409 : Nat) + (1264122517 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([11, 34, 5, 29, 39, 19, 36, 56, 59, 45, 0, 12, 20, 62, 26] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 42, 15, 27, 35, 27, 42, 58, 27, 15, 10, 15, 28, 63, 27, 42, 0, 38, 63, 38, 50, 38, 58, 58, 42, 2, 42, 50, 58, 58, 15, 38, 0, 13, 37, 23, 37, 61, 63, 37, 4, 13, 4, 63, 28, 27, 63, 13, 0, 63, 27, 61, 61, 63, 61, 28, 28, 28, 63, 28, 35, 38, 37, 63, 0, 55, 38, 63, 63, 37, 38, 38, 55, 63, 63, 27, 50, 23, 27, 55, 0, 55, 58, 27, 63, 17, 28, 23, 63, 27, 42, 38, 37, 61, 38, 55, 0, 60, 63, 37, 4, 4, 4, 60, 60, 58, 58, 61, 61, 63, 58, 60, 0, 58, 61, 48, 60, 60, 60, 58, 27, 58, 63, 63, 63, 27, 63, 58, 0, 63, 58, 63, 63, 63, 58, 15, 42, 37, 61, 37, 63, 37, 61, 63, 0, 40, 13, 61, 63, 63, 10, 2, 4, 28, 38, 17, 4, 48, 58, 40, 0, 4, 4, 60, 10, 15, 42, 13, 28, 38, 28, 4, 60, 63, 13, 4, 0, 28, 60, 28, 28, 50, 4, 28, 55, 23, 4, 60, 63, 61, 4, 28, 0, 60, 28, 63, 58, 63, 63, 63, 63, 60, 60, 63, 63, 60, 60, 60, 0, 58, 27, 58, 28, 28, 63, 27, 60, 58, 58, 63, 10, 28, 28, 58, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
