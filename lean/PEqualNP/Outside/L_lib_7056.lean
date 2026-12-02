import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7056 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3980653890 : Nat) + (3374205621 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3980653890 : Nat) + (3374205621 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3980653890 : Nat) + (3374205621 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3980653890 : Nat) + (3374205621 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([1, 16, 56, 39, 41, 49, 50, 32, 52, 6, 46, 59, 26, 29, 12] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 0, 57, 35, 33, 33, 48, 33, 53, 7, 47, 57, 25, 25, 9, 0, 0, 48, 55, 57, 48, 48, 48, 48, 20, 60, 58, 18, 28, 28, 57, 48, 0, 61, 57, 57, 58, 48, 60, 60, 60, 58, 58, 61, 60, 35, 55, 61, 0, 47, 55, 55, 38, 55, 38, 47, 55, 58, 61, 47, 33, 57, 57, 47, 0, 57, 58, 40, 61, 47, 47, 57, 58, 61, 45, 33, 48, 57, 55, 57, 0, 48, 48, 53, 55, 61, 57, 58, 61, 61, 48, 48, 58, 55, 58, 48, 0, 48, 54, 54, 58, 58, 58, 61, 60, 33, 48, 48, 38, 40, 48, 48, 0, 48, 38, 44, 58, 58, 61, 44, 53, 48, 60, 55, 61, 53, 54, 48, 0, 54, 60, 61, 60, 61, 60, 7, 20, 60, 38, 47, 55, 54, 38, 54, 0, 38, 58, 18, 28, 4, 47, 60, 60, 47, 47, 61, 58, 44, 60, 38, 0, 58, 58, 61, 44, 57, 58, 58, 55, 57, 57, 58, 58, 61, 58, 58, 0, 58, 61, 61, 25, 18, 58, 58, 58, 58, 58, 58, 60, 18, 58, 58, 0, 28, 28, 25, 28, 61, 61, 61, 61, 61, 61, 61, 28, 61, 61, 28, 0, 28, 9, 28, 60, 47, 45, 61, 60, 44, 60, 4, 44, 61, 28, 28, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
