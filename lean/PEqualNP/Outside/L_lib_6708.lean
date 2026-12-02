import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6708 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2340203698 : Nat) + (1541336624 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2340203698 : Nat) + (1541336624 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2340203698 : Nat) + (1541336624 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2340203698 : Nat) + (1541336624 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([1, 7, 21, 31, 10, 36, 45, 46, 60, 22, 55, 19, 49, 24] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 3, 17, 29, 9, 33, 33, 44, 61, 23, 53, 17, 33, 17, 3, 0, 23, 23, 14, 39, 39, 39, 63, 23, 39, 23, 53, 30, 17, 23, 0, 29, 30, 53, 61, 63, 61, 23, 53, 23, 53, 29, 29, 23, 29, 0, 30, 63, 63, 63, 63, 30, 63, 23, 63, 30, 9, 14, 30, 30, 0, 44, 44, 14, 58, 30, 63, 26, 58, 26, 33, 39, 53, 63, 44, 0, 44, 44, 44, 38, 53, 53, 53, 48, 33, 39, 61, 63, 44, 44, 0, 44, 61, 63, 63, 63, 61, 61, 44, 39, 63, 63, 14, 44, 44, 0, 44, 38, 63, 63, 63, 58, 61, 63, 61, 63, 58, 44, 61, 44, 0, 30, 63, 63, 61, 28, 23, 23, 23, 30, 30, 38, 63, 38, 30, 0, 23, 23, 53, 30, 53, 39, 53, 63, 63, 53, 63, 63, 63, 23, 0, 23, 53, 63, 17, 23, 23, 23, 26, 53, 63, 63, 63, 23, 23, 0, 17, 26, 33, 53, 53, 63, 58, 53, 61, 63, 61, 53, 53, 17, 0, 48, 17, 30, 29, 30, 26, 48, 61, 58, 28, 30, 63, 26, 48, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
