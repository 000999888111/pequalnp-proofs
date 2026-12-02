import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6718 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1538979260 : Nat) + (689335156 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1538979260 : Nat) + (689335156 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1538979260 : Nat) + (689335156 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1538979260 : Nat) + (689335156 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([49, 50, 61, 38, 41, 59, 25, 56, 3, 10, 30, 15, 37, 21, 52] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 51, 57, 55, 57, 57, 57, 57, 51, 58, 63, 63, 53, 53, 53, 51, 0, 63, 54, 58, 58, 58, 58, 51, 58, 62, 63, 55, 55, 54, 57, 63, 0, 63, 57, 63, 57, 60, 63, 63, 63, 63, 53, 53, 60, 55, 54, 63, 0, 47, 63, 63, 62, 39, 42, 62, 47, 39, 55, 54, 57, 58, 57, 47, 0, 57, 57, 57, 35, 42, 63, 47, 33, 57, 60, 57, 58, 63, 63, 57, 0, 57, 58, 51, 58, 63, 63, 63, 63, 63, 57, 58, 57, 63, 57, 57, 0, 57, 11, 26, 31, 31, 57, 29, 60, 57, 58, 60, 62, 57, 58, 57, 0, 58, 58, 62, 63, 60, 60, 60, 51, 51, 63, 39, 35, 51, 11, 58, 0, 11, 31, 11, 39, 1, 55, 58, 58, 63, 42, 42, 58, 26, 58, 11, 0, 26, 11, 47, 31, 62, 63, 62, 63, 62, 63, 63, 31, 62, 31, 26, 0, 31, 63, 31, 62, 63, 63, 63, 47, 47, 63, 31, 63, 11, 11, 31, 0, 47, 31, 63, 53, 55, 53, 39, 33, 63, 57, 60, 39, 47, 63, 47, 0, 53, 53, 53, 55, 53, 55, 57, 63, 29, 60, 1, 31, 31, 31, 53, 0, 53, 53, 54, 60, 54, 60, 63, 60, 60, 55, 62, 62, 63, 53, 53, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
