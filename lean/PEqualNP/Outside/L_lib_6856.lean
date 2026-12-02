import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6856 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((522475920 : Nat) + (3083561999 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((522475920 : Nat) + (3083561999 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((522475920 : Nat) + (3083561999 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((522475920 : Nat) + (3083561999 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([7, 21, 4, 14, 18, 45, 54, 63, 8, 11, 25, 60, 58, 34, 48, 51] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 23, 6, 15, 23, 47, 39, 47, 15, 15, 31, 62, 62, 39, 53, 39, 23, 0, 20, 31, 23, 53, 53, 53, 29, 31, 29, 53, 62, 53, 53, 53, 6, 20, 0, 6, 22, 44, 52, 62, 0, 15, 29, 52, 62, 38, 52, 53, 15, 31, 6, 0, 30, 47, 62, 62, 10, 15, 31, 62, 62, 38, 62, 62, 23, 23, 22, 30, 0, 62, 50, 62, 16, 19, 19, 62, 50, 50, 50, 50, 47, 53, 44, 47, 62, 0, 62, 47, 44, 47, 41, 44, 62, 47, 53, 59, 39, 53, 52, 62, 50, 62, 0, 62, 62, 62, 62, 62, 62, 50, 52, 50, 47, 53, 62, 62, 62, 47, 62, 0, 62, 59, 59, 62, 62, 62, 62, 59, 15, 29, 0, 10, 16, 44, 62, 62, 0, 10, 9, 44, 40, 40, 40, 59, 15, 31, 15, 15, 19, 47, 62, 59, 10, 0, 9, 62, 59, 10, 59, 59, 31, 29, 29, 31, 19, 41, 62, 59, 9, 9, 0, 29, 59, 59, 17, 59, 62, 53, 52, 62, 62, 44, 62, 62, 44, 62, 29, 0, 62, 62, 52, 62, 62, 62, 62, 62, 50, 62, 62, 62, 40, 59, 59, 62, 0, 50, 50, 59, 39, 53, 38, 38, 50, 47, 50, 62, 40, 10, 59, 62, 50, 0, 50, 50, 53, 53, 52, 62, 50, 53, 52, 62, 40, 59, 17, 52, 50, 50, 0, 50, 39, 53, 53, 62, 50, 59, 50, 59, 59, 59, 59, 62, 59, 50, 50, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
