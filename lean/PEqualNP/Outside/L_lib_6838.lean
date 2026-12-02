import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6838 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((799689629 : Nat) + (1794238826 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((799689629 : Nat) + (1794238826 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((799689629 : Nat) + (1794238826 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((799689629 : Nat) + (1794238826 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([4, 2, 14, 40, 48, 7, 33, 38, 47, 55, 17, 26, 9, 59, 61] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 6, 12, 44, 36, 6, 36, 36, 44, 39, 20, 30, 13, 63, 60, 6, 0, 10, 42, 50, 6, 34, 34, 42, 51, 18, 18, 10, 58, 63, 12, 10, 0, 44, 60, 15, 44, 6, 15, 63, 31, 30, 15, 63, 63, 44, 42, 44, 0, 56, 44, 41, 44, 44, 63, 56, 58, 41, 58, 60, 36, 50, 60, 56, 0, 51, 49, 50, 63, 51, 49, 58, 56, 58, 60, 6, 6, 15, 44, 51, 0, 39, 39, 39, 39, 5, 31, 15, 63, 63, 36, 34, 44, 41, 49, 39, 0, 39, 41, 51, 49, 58, 41, 51, 49, 36, 34, 6, 44, 50, 39, 39, 0, 39, 39, 51, 58, 44, 63, 63, 44, 42, 15, 44, 63, 39, 41, 39, 0, 63, 63, 63, 41, 63, 63, 39, 51, 63, 63, 51, 39, 51, 39, 63, 0, 51, 63, 63, 63, 63, 20, 18, 31, 56, 49, 5, 49, 51, 63, 51, 0, 18, 1, 51, 49, 30, 18, 30, 58, 58, 31, 58, 58, 63, 63, 18, 0, 10, 58, 63, 13, 10, 15, 41, 56, 15, 41, 44, 41, 63, 1, 10, 0, 41, 41, 63, 58, 63, 58, 58, 63, 51, 63, 63, 63, 51, 58, 41, 0, 63, 60, 63, 63, 60, 60, 63, 49, 63, 63, 63, 49, 63, 41, 63, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
