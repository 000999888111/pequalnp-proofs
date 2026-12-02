import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6648 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2951578449 : Nat) + (3093736663 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2951578449 : Nat) + (3093736663 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2951578449 : Nat) + (3093736663 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2951578449 : Nat) + (3093736663 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([23, 26, 0, 59, 50, 6, 53, 45, 15, 9, 42, 39, 33, 60] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 30, 20, 55, 55, 7, 55, 55, 7, 17, 62, 55, 55, 62, 30, 0, 10, 58, 58, 30, 62, 62, 30, 11, 58, 62, 58, 62, 20, 10, 0, 58, 48, 2, 52, 44, 14, 1, 40, 37, 1, 56, 55, 58, 58, 0, 58, 62, 57, 57, 11, 57, 58, 55, 57, 62, 55, 58, 48, 58, 0, 2, 55, 62, 62, 58, 58, 55, 51, 62, 7, 30, 2, 62, 2, 0, 55, 46, 14, 14, 46, 7, 37, 62, 55, 62, 52, 57, 55, 55, 0, 37, 55, 57, 62, 55, 37, 52, 55, 62, 44, 57, 62, 46, 37, 0, 13, 41, 46, 37, 41, 44, 7, 30, 14, 11, 62, 14, 55, 13, 0, 13, 46, 7, 41, 62, 17, 11, 1, 57, 58, 14, 57, 41, 13, 0, 41, 41, 41, 57, 62, 58, 40, 58, 58, 46, 62, 46, 46, 41, 0, 46, 41, 62, 55, 62, 37, 55, 55, 7, 55, 37, 7, 41, 46, 0, 37, 62, 55, 58, 1, 57, 51, 37, 37, 41, 41, 41, 41, 37, 0, 57, 62, 62, 56, 62, 62, 62, 52, 44, 62, 57, 62, 62, 57, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
