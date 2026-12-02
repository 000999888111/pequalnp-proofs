import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6638 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1398205485 : Nat) + (1265668834 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1398205485 : Nat) + (1265668834 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1398205485 : Nat) + (1265668834 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1398205485 : Nat) + (1265668834 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([44, 0, 17, 18, 59, 41, 56, 3, 38, 37, 13, 47, 14, 62, 28, 52] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 40, 61, 60, 63, 45, 60, 46, 46, 45, 45, 46, 46, 60, 60, 60, 40, 0, 16, 16, 58, 40, 48, 1, 36, 36, 12, 46, 12, 60, 16, 48, 61, 16, 0, 19, 51, 49, 49, 19, 55, 49, 29, 63, 31, 63, 29, 49, 60, 16, 19, 0, 58, 58, 58, 19, 50, 55, 31, 63, 26, 58, 26, 50, 63, 58, 51, 58, 0, 43, 58, 51, 63, 63, 63, 63, 63, 63, 63, 63, 45, 40, 49, 58, 43, 0, 40, 43, 46, 45, 45, 45, 46, 63, 61, 61, 60, 48, 49, 58, 58, 40, 0, 58, 60, 61, 61, 63, 60, 60, 60, 60, 46, 1, 19, 19, 51, 43, 58, 0, 35, 35, 9, 43, 7, 63, 31, 55, 46, 36, 55, 50, 63, 46, 60, 35, 0, 36, 46, 46, 46, 46, 60, 36, 45, 36, 49, 55, 63, 45, 61, 35, 36, 0, 45, 45, 46, 63, 61, 36, 45, 12, 29, 31, 63, 45, 61, 9, 46, 45, 0, 45, 12, 63, 29, 61, 46, 46, 63, 63, 63, 45, 63, 43, 46, 45, 45, 0, 46, 63, 63, 63, 46, 12, 31, 26, 63, 46, 60, 7, 46, 46, 12, 46, 0, 46, 12, 60, 60, 60, 63, 58, 63, 63, 60, 63, 46, 63, 63, 63, 46, 0, 60, 60, 60, 16, 29, 26, 63, 61, 60, 31, 60, 61, 29, 63, 12, 60, 0, 60, 60, 48, 49, 50, 63, 61, 60, 55, 36, 36, 61, 63, 60, 60, 60, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
