import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7288 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2393937260 : Nat) + (2802036935 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2393937260 : Nat) + (2802036935 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2393937260 : Nat) + (2802036935 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2393937260 : Nat) + (2802036935 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([3, 5, 20, 8, 23, 25, 39, 44, 6, 15, 26, 33, 56, 61] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 1, 0, 0, 7, 1, 7, 0, 7, 7, 11, 1, 0, 1, 1, 0, 4, 0, 7, 1, 7, 4, 4, 7, 0, 1, 0, 13, 0, 4, 0, 0, 22, 16, 4, 4, 4, 4, 16, 0, 16, 28, 0, 0, 0, 0, 0, 9, 0, 40, 0, 9, 24, 0, 24, 9, 7, 7, 22, 0, 0, 17, 7, 4, 7, 7, 18, 1, 16, 29, 1, 1, 16, 9, 17, 0, 1, 9, 0, 9, 24, 1, 24, 29, 7, 7, 4, 0, 7, 1, 0, 36, 7, 7, 7, 35, 35, 37, 0, 4, 4, 40, 4, 9, 36, 0, 4, 13, 14, 36, 40, 60, 7, 4, 4, 0, 7, 0, 7, 4, 0, 7, 14, 0, 0, 4, 7, 7, 4, 9, 7, 9, 7, 13, 7, 0, 11, 1, 9, 13, 11, 0, 16, 24, 18, 24, 7, 14, 14, 11, 0, 0, 24, 24, 1, 1, 0, 0, 1, 1, 35, 36, 0, 1, 0, 0, 40, 37, 0, 0, 16, 24, 16, 24, 35, 40, 0, 9, 24, 40, 0, 60, 1, 13, 28, 9, 29, 29, 37, 60, 4, 13, 24, 37, 60, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
