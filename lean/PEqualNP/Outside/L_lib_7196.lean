import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7196 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1707448052 : Nat) + (1520671689 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1707448052 : Nat) + (1520671689 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1707448052 : Nat) + (1520671689 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1707448052 : Nat) + (1520671689 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([23, 30, 57, 48, 40, 38, 35, 24, 15, 2, 5, 60, 53, 12, 9, 29] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 31, 63, 54, 63, 54, 51, 31, 31, 19, 21, 63, 21, 31, 31, 31, 31, 0, 63, 58, 58, 54, 63, 28, 31, 14, 31, 28, 63, 28, 31, 31, 63, 63, 0, 56, 56, 63, 51, 56, 63, 58, 61, 61, 61, 61, 25, 61, 54, 58, 56, 0, 56, 54, 51, 56, 63, 50, 52, 56, 52, 56, 56, 61, 63, 58, 56, 56, 0, 46, 42, 56, 46, 42, 45, 56, 61, 8, 8, 61, 54, 54, 63, 54, 46, 0, 34, 58, 46, 34, 37, 54, 54, 46, 46, 63, 51, 63, 51, 51, 42, 34, 0, 58, 11, 34, 37, 63, 51, 46, 33, 63, 31, 28, 56, 56, 56, 58, 58, 0, 31, 8, 28, 56, 61, 28, 25, 28, 31, 31, 63, 63, 46, 46, 11, 31, 0, 14, 13, 63, 63, 14, 13, 31, 19, 14, 58, 50, 42, 34, 34, 8, 14, 0, 3, 58, 54, 14, 11, 31, 21, 31, 61, 52, 45, 37, 37, 28, 13, 3, 0, 61, 37, 13, 13, 21, 63, 28, 61, 56, 56, 54, 63, 56, 63, 58, 61, 0, 61, 28, 61, 61, 21, 63, 61, 52, 61, 54, 51, 61, 63, 54, 37, 61, 0, 61, 61, 61, 31, 28, 61, 56, 8, 46, 46, 28, 14, 14, 13, 28, 61, 0, 13, 28, 31, 31, 25, 56, 8, 46, 33, 25, 13, 11, 13, 61, 61, 13, 0, 25, 31, 31, 61, 61, 61, 63, 63, 28, 31, 31, 21, 61, 61, 28, 25, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
