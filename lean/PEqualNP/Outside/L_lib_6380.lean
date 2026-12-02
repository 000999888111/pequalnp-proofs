import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6380 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3846288804 : Nat) + (2661495227 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3846288804 : Nat) + (2661495227 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3846288804 : Nat) + (2661495227 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3846288804 : Nat) + (2661495227 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([2, 22, 60, 16, 57, 58, 8, 63, 29, 32, 35, 53, 45, 7] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 18, 62, 18, 56, 50, 0, 62, 28, 34, 34, 54, 47, 6, 18, 0, 62, 20, 62, 62, 28, 62, 28, 54, 54, 54, 62, 23, 62, 62, 0, 56, 61, 62, 56, 62, 61, 56, 62, 61, 61, 62, 18, 20, 56, 0, 56, 56, 0, 62, 28, 0, 51, 52, 61, 23, 56, 62, 61, 56, 0, 56, 56, 61, 61, 56, 51, 61, 61, 61, 50, 62, 62, 56, 56, 0, 56, 62, 62, 56, 51, 62, 62, 62, 0, 28, 56, 0, 56, 56, 0, 62, 28, 0, 43, 61, 41, 14, 62, 62, 62, 62, 61, 62, 62, 0, 61, 62, 51, 61, 61, 47, 28, 28, 61, 28, 61, 62, 28, 61, 0, 61, 61, 61, 61, 23, 34, 54, 56, 0, 56, 56, 0, 62, 61, 0, 34, 52, 41, 38, 34, 54, 62, 51, 51, 51, 43, 51, 61, 34, 0, 51, 47, 3, 54, 54, 61, 52, 61, 62, 61, 61, 61, 52, 51, 0, 61, 23, 47, 62, 61, 61, 61, 62, 41, 61, 61, 41, 47, 61, 0, 47, 6, 23, 62, 23, 61, 62, 14, 47, 23, 38, 3, 23, 47, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
