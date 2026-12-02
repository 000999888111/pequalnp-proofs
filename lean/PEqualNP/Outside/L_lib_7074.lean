import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7074 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2032708524 : Nat) + (1758412148 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2032708524 : Nat) + (1758412148 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2032708524 : Nat) + (1758412148 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2032708524 : Nat) + (1758412148 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([2, 24, 30, 40, 9, 7, 21, 61, 37, 38, 55, 48, 19, 43] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 26, 26, 32, 10, 6, 23, 63, 39, 6, 39, 32, 18, 35, 26, 0, 26, 56, 25, 31, 25, 60, 60, 60, 63, 56, 26, 58, 26, 26, 0, 60, 31, 31, 31, 63, 63, 46, 63, 60, 31, 63, 32, 56, 60, 0, 41, 47, 60, 60, 41, 46, 63, 56, 58, 41, 10, 25, 31, 41, 0, 1, 25, 57, 41, 47, 63, 57, 25, 41, 6, 31, 31, 47, 1, 0, 23, 63, 39, 39, 39, 53, 23, 47, 23, 25, 31, 60, 25, 23, 0, 53, 53, 53, 53, 53, 23, 63, 63, 60, 63, 60, 57, 63, 53, 0, 53, 63, 63, 60, 63, 63, 39, 60, 63, 41, 41, 39, 53, 53, 0, 39, 53, 53, 53, 47, 6, 60, 46, 46, 47, 39, 53, 63, 39, 0, 39, 52, 39, 47, 39, 63, 63, 63, 63, 39, 53, 63, 53, 39, 0, 53, 23, 63, 32, 56, 60, 56, 57, 53, 53, 60, 53, 52, 53, 0, 18, 58, 18, 26, 31, 58, 25, 23, 23, 63, 53, 39, 23, 18, 0, 35, 35, 58, 63, 41, 41, 47, 63, 63, 47, 47, 63, 58, 35, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
