import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6322 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1268746510 : Nat) + (3387872324 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1268746510 : Nat) + (3387872324 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1268746510 : Nat) + (3387872324 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1268746510 : Nat) + (3387872324 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([8, 56, 20, 30, 44, 42, 47, 1, 11, 25, 2, 54, 59, 23, 49] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 40, 28, 28, 40, 40, 45, 9, 10, 9, 10, 60, 58, 31, 57, 40, 0, 60, 60, 60, 58, 61, 57, 58, 57, 58, 60, 58, 61, 57, 28, 60, 0, 28, 60, 60, 61, 21, 31, 29, 22, 52, 61, 22, 52, 28, 60, 28, 0, 60, 58, 31, 31, 31, 31, 26, 22, 58, 31, 61, 40, 60, 60, 60, 0, 40, 45, 45, 45, 61, 40, 60, 61, 61, 61, 40, 58, 60, 58, 40, 0, 43, 43, 43, 58, 10, 58, 58, 58, 58, 45, 61, 61, 31, 45, 43, 0, 45, 43, 61, 43, 39, 43, 39, 61, 9, 57, 21, 31, 45, 43, 45, 0, 9, 9, 0, 52, 57, 21, 33, 10, 58, 31, 31, 45, 43, 43, 9, 0, 9, 10, 58, 43, 31, 57, 9, 57, 29, 31, 61, 58, 61, 9, 9, 0, 26, 61, 57, 31, 57, 10, 58, 22, 26, 40, 10, 43, 0, 10, 26, 0, 22, 58, 22, 48, 60, 60, 52, 22, 60, 58, 39, 52, 58, 61, 22, 0, 58, 22, 52, 58, 58, 61, 58, 61, 58, 43, 57, 43, 57, 58, 58, 0, 31, 57, 31, 61, 22, 31, 61, 58, 39, 21, 31, 31, 22, 22, 31, 0, 21, 57, 57, 52, 61, 61, 58, 61, 33, 57, 57, 48, 52, 57, 21, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
