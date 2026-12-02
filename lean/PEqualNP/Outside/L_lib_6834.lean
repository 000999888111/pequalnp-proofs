import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6834 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3394163567 : Nat) + (976089298 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3394163567 : Nat) + (976089298 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3394163567 : Nat) + (976089298 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3394163567 : Nat) + (976089298 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([5, 33, 48, 53, 60, 36, 39, 12, 15, 0, 6, 17, 51, 57] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 37, 4, 21, 4, 4, 7, 4, 7, 4, 4, 21, 7, 13, 37, 0, 32, 37, 32, 32, 35, 4, 7, 32, 4, 49, 35, 41, 4, 32, 0, 49, 52, 32, 32, 4, 4, 16, 4, 16, 49, 49, 21, 37, 49, 0, 52, 37, 37, 4, 7, 4, 4, 21, 49, 49, 4, 32, 52, 52, 0, 52, 37, 28, 13, 4, 4, 16, 49, 56, 4, 32, 32, 37, 52, 0, 37, 4, 4, 4, 4, 4, 32, 32, 7, 35, 32, 37, 37, 37, 0, 4, 7, 4, 7, 7, 35, 35, 4, 4, 4, 4, 28, 4, 4, 0, 13, 4, 4, 4, 4, 13, 7, 7, 4, 7, 13, 4, 7, 13, 0, 4, 7, 7, 7, 11, 4, 32, 16, 4, 4, 4, 4, 4, 4, 0, 4, 16, 16, 16, 4, 4, 4, 4, 4, 4, 7, 4, 7, 4, 0, 4, 7, 4, 21, 49, 16, 21, 16, 4, 7, 4, 7, 16, 4, 0, 49, 49, 7, 35, 49, 49, 49, 32, 35, 4, 7, 16, 7, 49, 0, 49, 13, 41, 49, 49, 56, 32, 35, 13, 11, 16, 4, 49, 49, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
