import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6576 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2028622902 : Nat) + (2465233247 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2028622902 : Nat) + (2465233247 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2028622902 : Nat) + (2465233247 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2028622902 : Nat) + (2465233247 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([57, 27, 43, 45, 63, 2, 29, 33, 40, 4, 17, 60, 53, 38, 14, 22] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 59, 59, 61, 61, 59, 61, 49, 56, 61, 49, 61, 61, 62, 62, 62, 59, 0, 59, 61, 59, 26, 31, 59, 59, 31, 25, 62, 61, 62, 31, 31, 59, 59, 0, 47, 59, 42, 61, 41, 42, 47, 59, 62, 61, 47, 47, 62, 61, 61, 47, 0, 61, 47, 61, 41, 41, 37, 61, 61, 61, 47, 47, 62, 61, 59, 59, 61, 0, 62, 61, 61, 62, 62, 61, 62, 61, 62, 62, 62, 59, 26, 42, 47, 62, 0, 31, 3, 42, 6, 18, 62, 51, 6, 6, 18, 61, 31, 61, 61, 61, 31, 0, 61, 61, 20, 25, 61, 61, 62, 31, 31, 49, 59, 41, 41, 61, 3, 61, 0, 41, 37, 49, 61, 49, 39, 47, 51, 56, 59, 42, 41, 62, 42, 61, 41, 0, 8, 56, 56, 61, 42, 42, 62, 61, 31, 47, 37, 62, 6, 20, 37, 8, 0, 20, 20, 37, 6, 6, 20, 49, 25, 59, 61, 61, 18, 25, 49, 56, 20, 0, 61, 49, 51, 31, 20, 61, 62, 62, 61, 62, 62, 61, 61, 56, 20, 61, 0, 61, 62, 62, 62, 61, 61, 61, 61, 61, 51, 61, 49, 61, 37, 49, 61, 0, 39, 62, 20, 62, 62, 47, 47, 62, 6, 62, 39, 42, 6, 51, 62, 39, 0, 6, 6, 62, 31, 47, 47, 62, 6, 31, 47, 42, 6, 31, 62, 62, 6, 0, 6, 62, 31, 62, 62, 62, 18, 31, 51, 62, 20, 20, 62, 20, 6, 6, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
