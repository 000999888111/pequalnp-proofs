import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6960 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2102559530 : Nat) + (4013087004 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2102559530 : Nat) + (4013087004 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2102559530 : Nat) + (4013087004 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2102559530 : Nat) + (4013087004 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([5, 3, 34, 9, 15, 17, 29, 22, 43, 52, 44, 27, 62, 24, 57] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 7, 39, 13, 13, 21, 21, 23, 45, 37, 45, 31, 60, 25, 45, 7, 0, 2, 11, 11, 19, 31, 23, 11, 55, 45, 19, 55, 25, 51, 39, 2, 0, 42, 42, 51, 60, 54, 42, 54, 42, 51, 54, 50, 51, 13, 11, 42, 0, 13, 25, 25, 31, 41, 60, 45, 25, 60, 25, 41, 13, 11, 42, 13, 0, 31, 31, 31, 11, 60, 45, 31, 31, 31, 45, 21, 19, 51, 25, 31, 0, 25, 23, 51, 48, 60, 25, 60, 25, 25, 21, 31, 60, 25, 31, 25, 0, 31, 45, 60, 60, 31, 60, 25, 25, 23, 23, 54, 31, 31, 23, 31, 0, 55, 54, 60, 31, 54, 18, 60, 45, 11, 42, 41, 11, 51, 45, 55, 0, 60, 45, 11, 42, 42, 41, 37, 55, 54, 60, 60, 48, 60, 54, 60, 0, 60, 60, 60, 60, 60, 45, 45, 42, 45, 45, 60, 60, 60, 45, 60, 0, 60, 60, 60, 60, 31, 19, 51, 25, 31, 25, 31, 31, 11, 60, 60, 0, 31, 25, 25, 60, 55, 54, 60, 31, 60, 60, 54, 42, 60, 60, 31, 0, 60, 60, 25, 25, 50, 25, 31, 25, 25, 18, 42, 60, 60, 25, 60, 0, 25, 45, 51, 51, 41, 45, 25, 25, 60, 41, 60, 60, 25, 60, 25, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
