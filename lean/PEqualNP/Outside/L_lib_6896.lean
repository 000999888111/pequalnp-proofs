import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6896 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1645665173 : Nat) + (3896191910 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1645665173 : Nat) + (3896191910 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1645665173 : Nat) + (3896191910 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1645665173 : Nat) + (3896191910 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([18, 34, 17, 29, 39, 51, 63, 30, 15, 43, 40, 0, 20, 48, 33] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 50, 19, 31, 55, 50, 58, 26, 31, 58, 58, 16, 22, 50, 50, 50, 0, 50, 60, 38, 50, 58, 58, 47, 42, 42, 32, 54, 50, 35, 19, 50, 0, 21, 55, 19, 57, 31, 31, 57, 57, 16, 21, 16, 1, 31, 60, 21, 0, 55, 57, 31, 31, 31, 57, 60, 28, 28, 60, 57, 55, 38, 55, 55, 0, 55, 55, 55, 47, 47, 47, 38, 55, 55, 35, 50, 50, 19, 57, 55, 0, 55, 58, 55, 35, 58, 50, 55, 50, 35, 58, 58, 57, 31, 55, 55, 0, 31, 47, 47, 60, 60, 60, 60, 57, 26, 58, 31, 31, 55, 58, 31, 0, 31, 58, 60, 28, 28, 60, 60, 31, 47, 31, 31, 47, 55, 47, 31, 0, 47, 47, 13, 31, 60, 47, 58, 42, 57, 57, 47, 35, 47, 58, 47, 0, 42, 42, 60, 58, 35, 58, 42, 57, 60, 47, 58, 60, 60, 47, 42, 0, 32, 60, 56, 32, 16, 32, 16, 28, 38, 50, 60, 28, 13, 42, 32, 0, 16, 32, 32, 22, 54, 21, 28, 55, 55, 60, 28, 31, 60, 60, 16, 0, 16, 36, 50, 50, 16, 60, 55, 50, 60, 60, 60, 58, 56, 32, 16, 0, 32, 50, 35, 1, 57, 35, 35, 57, 60, 47, 35, 32, 32, 36, 32, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
