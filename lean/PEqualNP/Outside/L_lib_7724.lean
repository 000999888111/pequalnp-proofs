import Mathlib

theorem PEqualNP.Outside.L_lib_7724 :
    ∀ (v : ℕ) (x : Fin (v * v) → Bool), let edge := fun (i j : Fin v) => (List.ofFn x).getD (i.val * v + j.val) false; (∀ a : ℕ, 1 ≤ a → a ≤ v → v - a + 1 ≤ (Finset.univ.filter (fun i : Fin v => a ≤ (Finset.univ.filter (fun j : Fin v => edge i j = true)).card)).card ∨ a ≤ (Finset.univ.filter (fun j : Fin v => v - a + 1 ≤ (Finset.univ.filter (fun i : Fin v => edge i j = true)).card)).card) → (∀ S : Finset (Fin v), S.card ≤ (Finset.univ.filter (fun j : Fin v => 0 < (S.filter (fun i => edge i j = true)).card)).card) ∧ (∃ π : Equiv.Perm (Fin v), ∀ i : Fin v, edge i (π i) = true) := by
  intro v x edge degreeTest
  let row (i : Fin v) := Finset.univ.filter (fun j : Fin v => edge i j = true)
  let col (j : Fin v) := Finset.univ.filter (fun i : Fin v => edge i j = true)
  let nbr (S : Finset (Fin v)) :=
    Finset.univ.filter (fun j : Fin v => 0 < (S.filter (fun i => edge i j = true)).card)
  have mem_nbr (S : Finset (Fin v)) (j : Fin v) :
      j ∈ nbr S ↔ ∃ i ∈ S, edge i j = true := by
    simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_pos,
      Finset.Nonempty]
  have hall (S : Finset (Fin v)) : S.card ≤ (nbr S).card := by
    by_contra notHall
    have deficient : (nbr S).card < S.card := lt_of_not_ge notHall
    have positive : 1 ≤ S.card := by omega
    have bounded : S.card ≤ v := by
      simpa using Finset.card_le_univ S
    have outside_card : ((Finset.univ : Finset (Fin v)) \ S).card = v - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
      simp
    rcases degreeTest S.card positive bounded with many | many
    · change v - S.card + 1 ≤ (Finset.univ.filter (fun i => S.card ≤ (row i).card)).card at many
      have high_outside : Finset.univ.filter (fun i => S.card ≤ (row i).card) ⊆
          Finset.univ \ S := by
        intro i hi
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        intro hiS
        have sub : row i ⊆ nbr S := by
          intro j hj
          exact (mem_nbr S j).mpr ⟨i, hiS, (Finset.mem_filter.mp hj).2⟩
        exact (not_le_of_gt (lt_of_le_of_lt (Finset.card_le_card sub) deficient))
          (Finset.mem_filter.mp hi).2
      have small := Finset.card_le_card high_outside
      rw [outside_card] at small
      omega
    · change S.card ≤ (Finset.univ.filter (fun j => v - S.card + 1 ≤ (col j).card)).card at many
      have high_inside : Finset.univ.filter (fun j => v - S.card + 1 ≤ (col j).card) ⊆
          nbr S := by
        intro j hj
        by_contra hjN
        have sub : col j ⊆ Finset.univ \ S := by
          intro i hi
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiS =>
            hjN ((mem_nbr S j).mpr ⟨i, hiS, (Finset.mem_filter.mp hi).2⟩)⟩
        have small := Finset.card_le_card sub
        rw [outside_card] at small
        have high := (Finset.mem_filter.mp hj).2
        omega
      exact (not_le_of_gt deficient) (many.trans (Finset.card_le_card high_inside))
  refine ⟨hall, ?_⟩
  have hall_union (S : Finset (Fin v)) : S.card ≤ (S.biUnion row).card := by
    have union_eq : S.biUnion row = nbr S := by
      ext j
      rw [Finset.mem_biUnion, mem_nbr]
      simp [row]
    rw [union_eq]
    exact hall S
  obtain ⟨f, inj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective row).mp hall_union
  have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, rfl⟩
  refine ⟨Equiv.ofBijective f bij, fun i => ?_⟩
  exact (Finset.mem_filter.mp (hf i)).2
