import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7296 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((452918089 : Nat) + (1862529657 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((452918089 : Nat) + (1862529657 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((452918089 : Nat) + (1862529657 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((452918089 : Nat) + (1862529657 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([35, 28, 8, 32, 37, 61, 62, 38, 47, 59, 11, 49, 18, 21] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 63, 43, 34, 39, 63, 63, 39, 43, 51, 43, 51, 51, 55, 63, 0, 24, 60, 60, 60, 60, 60, 63, 63, 31, 60, 30, 29, 43, 24, 0, 40, 40, 60, 60, 42, 43, 43, 10, 40, 26, 29, 34, 60, 40, 0, 33, 60, 60, 34, 43, 51, 43, 33, 50, 53, 39, 60, 40, 33, 0, 53, 63, 39, 39, 63, 43, 53, 55, 53, 63, 60, 60, 60, 53, 0, 63, 63, 63, 63, 63, 53, 63, 53, 63, 60, 60, 60, 63, 63, 0, 54, 63, 63, 63, 63, 54, 63, 39, 60, 42, 34, 39, 63, 54, 0, 39, 63, 43, 55, 54, 55, 43, 63, 43, 43, 39, 63, 63, 39, 0, 63, 43, 63, 63, 63, 51, 63, 43, 51, 63, 63, 63, 63, 63, 0, 43, 51, 51, 63, 43, 31, 10, 43, 43, 63, 63, 43, 43, 43, 0, 51, 26, 31, 51, 60, 40, 33, 53, 53, 63, 55, 63, 51, 51, 0, 51, 53, 51, 30, 26, 50, 55, 63, 54, 54, 63, 51, 26, 51, 0, 16, 55, 29, 29, 53, 53, 53, 63, 55, 63, 63, 31, 53, 16, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
