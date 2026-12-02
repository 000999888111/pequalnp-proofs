import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6562 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((226686836 : Nat) + (3943684783 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((226686836 : Nat) + (3943684783 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((226686836 : Nat) + (3943684783 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((226686836 : Nat) + (3943684783 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([23, 17, 27, 61, 56, 62, 44, 15, 4, 2, 8, 37, 32, 41] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 21, 31, 55, 60, 55, 60, 31, 22, 22, 31, 55, 55, 55, 21, 0, 25, 53, 25, 60, 60, 31, 21, 19, 25, 53, 16, 25, 31, 25, 0, 31, 58, 58, 60, 31, 31, 19, 25, 55, 58, 25, 55, 53, 31, 0, 60, 60, 60, 45, 60, 60, 60, 53, 60, 45, 60, 25, 58, 60, 0, 60, 60, 60, 60, 58, 40, 60, 40, 40, 55, 60, 58, 60, 60, 0, 60, 31, 60, 58, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 0, 45, 36, 42, 40, 45, 40, 45, 31, 31, 31, 45, 60, 31, 45, 0, 7, 11, 11, 45, 45, 45, 22, 21, 31, 60, 60, 60, 36, 7, 0, 0, 0, 36, 36, 45, 22, 19, 19, 60, 58, 58, 42, 11, 0, 0, 0, 38, 0, 42, 31, 25, 25, 60, 40, 60, 40, 11, 0, 0, 0, 45, 40, 40, 55, 53, 55, 53, 60, 60, 45, 45, 36, 38, 45, 0, 36, 45, 55, 16, 58, 60, 40, 60, 40, 45, 36, 0, 40, 36, 0, 40, 55, 25, 25, 45, 40, 60, 45, 45, 45, 42, 40, 45, 40, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
