import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6962 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3692907036 : Nat) + (3879320902 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3692907036 : Nat) + (3879320902 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3692907036 : Nat) + (3879320902 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3692907036 : Nat) + (3879320902 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([33, 4, 9, 14, 28, 38, 51, 2, 16, 53, 57, 43, 40, 45, 27, 62] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 37, 41, 46, 60, 39, 49, 35, 49, 49, 49, 41, 41, 41, 59, 60, 37, 0, 13, 12, 12, 36, 55, 6, 0, 37, 60, 46, 36, 37, 29, 60, 41, 13, 0, 15, 29, 46, 59, 10, 25, 49, 41, 41, 41, 41, 25, 60, 46, 12, 15, 0, 12, 46, 59, 10, 24, 60, 60, 46, 46, 46, 15, 46, 60, 12, 29, 12, 0, 60, 60, 24, 24, 60, 60, 60, 60, 60, 29, 60, 39, 36, 46, 46, 60, 0, 55, 6, 54, 55, 60, 46, 46, 46, 59, 54, 49, 55, 59, 59, 60, 55, 0, 50, 50, 55, 59, 59, 59, 59, 59, 59, 35, 6, 10, 10, 24, 6, 50, 0, 0, 55, 59, 35, 32, 46, 10, 54, 49, 0, 25, 24, 24, 54, 50, 0, 0, 49, 49, 59, 32, 60, 25, 60, 49, 37, 49, 60, 60, 55, 55, 55, 49, 0, 49, 59, 60, 37, 59, 60, 49, 60, 41, 60, 60, 60, 59, 59, 49, 49, 0, 59, 41, 41, 59, 60, 41, 46, 41, 46, 60, 46, 59, 35, 59, 59, 59, 0, 41, 41, 59, 59, 41, 36, 41, 46, 60, 46, 59, 32, 32, 60, 41, 41, 0, 41, 59, 60, 41, 37, 41, 46, 60, 46, 59, 46, 60, 37, 41, 41, 41, 0, 59, 60, 59, 29, 25, 15, 29, 59, 59, 10, 25, 59, 59, 59, 59, 59, 0, 59, 60, 60, 60, 46, 60, 54, 59, 54, 60, 60, 60, 59, 60, 60, 59, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
