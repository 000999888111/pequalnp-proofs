import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6710 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((765025120 : Nat) + (198743350 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((765025120 : Nat) + (198743350 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((765025120 : Nat) + (198743350 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((765025120 : Nat) + (198743350 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([29, 47, 5, 33, 6, 34, 9, 36, 12, 20, 54, 23, 27, 24, 57] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 63, 21, 61, 31, 63, 25, 61, 28, 28, 63, 31, 31, 28, 61, 63, 0, 45, 45, 46, 46, 45, 46, 46, 63, 63, 63, 63, 63, 63, 21, 45, 0, 1, 7, 39, 13, 4, 13, 21, 53, 21, 31, 28, 61, 61, 45, 1, 0, 39, 35, 41, 32, 45, 53, 53, 53, 49, 49, 49, 31, 46, 7, 39, 0, 38, 15, 38, 4, 22, 38, 22, 31, 30, 63, 63, 46, 39, 35, 38, 0, 43, 38, 46, 50, 50, 50, 58, 58, 58, 25, 45, 13, 41, 15, 43, 0, 45, 13, 28, 63, 31, 25, 25, 41, 61, 46, 4, 32, 38, 38, 45, 0, 4, 4, 38, 53, 63, 60, 61, 28, 46, 13, 45, 4, 46, 13, 4, 0, 28, 62, 31, 31, 28, 61, 28, 63, 21, 53, 22, 50, 28, 4, 28, 0, 22, 22, 31, 28, 61, 63, 63, 53, 53, 38, 50, 63, 38, 62, 22, 0, 22, 63, 62, 63, 31, 63, 21, 53, 22, 50, 31, 53, 31, 22, 22, 0, 31, 31, 63, 31, 63, 31, 49, 31, 58, 25, 63, 31, 31, 63, 31, 0, 25, 25, 28, 63, 28, 49, 30, 58, 25, 60, 28, 28, 62, 31, 25, 0, 25, 61, 63, 61, 49, 63, 58, 41, 61, 61, 61, 63, 63, 25, 25, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
