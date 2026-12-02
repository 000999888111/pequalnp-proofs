import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6910 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2675843366 : Nat) + (2948812445 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2675843366 : Nat) + (2948812445 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2675843366 : Nat) + (2948812445 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2675843366 : Nat) + (2948812445 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([8, 13, 28, 36, 46, 1, 2, 22, 35, 55, 41, 61, 31, 48, 19, 58] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 12, 12, 44, 44, 9, 10, 30, 40, 62, 40, 60, 30, 40, 16, 40, 12, 0, 29, 45, 47, 9, 15, 30, 47, 53, 45, 45, 29, 60, 29, 62, 12, 29, 0, 60, 62, 29, 30, 30, 62, 62, 60, 60, 30, 60, 30, 62, 44, 45, 60, 0, 44, 37, 38, 52, 38, 53, 45, 60, 62, 52, 53, 62, 44, 47, 62, 44, 0, 47, 38, 62, 47, 62, 47, 62, 62, 62, 62, 62, 9, 9, 29, 37, 47, 0, 3, 23, 33, 53, 33, 53, 29, 33, 3, 51, 10, 15, 30, 38, 38, 3, 0, 6, 3, 51, 40, 62, 30, 50, 3, 50, 30, 30, 30, 52, 62, 23, 6, 0, 51, 23, 62, 62, 30, 52, 23, 62, 40, 47, 62, 38, 47, 33, 3, 51, 0, 51, 33, 53, 51, 51, 51, 51, 62, 53, 62, 53, 62, 53, 51, 23, 51, 0, 53, 53, 23, 53, 51, 62, 40, 45, 60, 45, 47, 33, 40, 62, 33, 53, 0, 45, 47, 40, 51, 40, 60, 45, 60, 60, 62, 53, 62, 62, 53, 53, 45, 0, 29, 60, 53, 62, 30, 29, 30, 62, 62, 29, 30, 30, 51, 23, 47, 29, 0, 62, 23, 62, 40, 60, 60, 52, 62, 33, 50, 52, 51, 53, 40, 60, 62, 0, 51, 50, 16, 29, 30, 53, 62, 3, 3, 23, 51, 51, 51, 53, 23, 51, 0, 51, 40, 62, 62, 62, 62, 51, 50, 62, 51, 62, 40, 62, 62, 50, 51, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
