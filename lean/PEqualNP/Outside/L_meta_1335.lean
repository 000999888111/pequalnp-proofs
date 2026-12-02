import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_1335 : ∀ (q : ℕ) (L : Fin (q ^ 2 + q + 1) → Finset (Fin (q ^ 2 + q + 1))), 2 ≤ q →
  (∀ i : Fin (q ^ 2 + q + 1), (L i).card = q + 1) →
  (∀ i j : Fin (q ^ 2 + q + 1), i ≠ j → (L i ∩ L j).card = 1) →
  (∀ p p' : Fin (q ^ 2 + q + 1), p ≠ p' → ∃ i : Fin (q ^ 2 + q + 1), p ∈ L i ∧ p' ∈ L i) →
  ∀ z : Finset (Fin (q ^ 2 + q + 1)),
    ∑ i : Fin (q ^ 2 + q + 1), (L i ∩ z).card = (q + 1) * z.card ∧
    ∑ i : Fin (q ^ 2 + q + 1), (L i ∩ z).card * ((L i ∩ z).card - 1) = z.card * (z.card - 1) := by
  intro q L hq hsize hinter hline z
  let N := q ^ 2 + q + 1
  have uniqueLine {i j p p' : Fin N} (hn : p ≠ p')
      (hi : p ∈ L i) (hi' : p' ∈ L i) (hj : p ∈ L j) (hj' : p' ∈ L j) : i = j := by
    by_contra hij
    have hsub : ({p, p'} : Finset (Fin N)) ⊆ L i ∩ L j := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_inter.mpr ⟨hi, hj⟩
      · have : x = p' := Finset.mem_singleton.mp hx
        subst x
        exact Finset.mem_inter.mpr ⟨hi', hj'⟩
    have hle := Finset.card_le_card hsub
    rw [hinter i j hij] at hle
    simp [hn] at hle
  have through (p : Fin N) : ((Finset.univ : Finset (Fin N)).filter (fun i => p ∈ L i)).card = q + 1 := by
    let T := (Finset.univ : Finset (Fin N)).filter (fun i => p ∈ L i)
    have hT (i : Fin N) (hi : i ∈ T) : p ∈ L i := (Finset.mem_filter.mp hi).2
    have hdisj : (T : Set (Fin N)).PairwiseDisjoint (fun i => (L i).erase p) := by
      intro i hi j hj hij
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨hne, hxi⟩ := Finset.mem_erase.mp hx
      exact hij (uniqueLine hne hxi (hT i hi) (Finset.mem_erase.mp hy).2 (hT j hj))
    have hcover : T.biUnion (fun i => (L i).erase p) = Finset.univ.erase p := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, Finset.mem_univ _⟩
      · intro hx
        have hne := (Finset.mem_erase.mp hx).1
        obtain ⟨i, hxi, hpi⟩ := hline x p hne
        exact Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi⟩, Finset.mem_erase.mpr ⟨hne, hxi⟩⟩
    have hsum : T.card * q = ∑ i ∈ T, ((L i).erase p).card := by
      symm
      calc
        _ = ∑ _ ∈ T, q := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.card_erase_of_mem (hT i hi), hsize]
          simp
        _ = _ := by simp
    have hmul : T.card * q = (q + 1) * q := by
      rw [hsum, ← Finset.card_biUnion hdisj, hcover,
        Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]
      dsimp [N]
      ring
    exact mul_right_cancel₀ (by omega : q ≠ 0) hmul
  constructor
  · have hrow (i : Fin N) : (L i ∩ z).card = ∑ p ∈ z, if p ∈ L i then 1 else 0 := by
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      congr 1
      ext p
      simp [and_comm]
    have hcol (p : Fin N) : (∑ i : Fin N, if p ∈ L i then 1 else 0) = q + 1 := by
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      exact through p
    calc
      _ = ∑ i : Fin N, ∑ p ∈ z, if p ∈ L i then 1 else 0 :=
        Finset.sum_congr rfl (fun i _ => hrow i)
      _ = ∑ p ∈ z, ∑ i : Fin N, if p ∈ L i then 1 else 0 := Finset.sum_comm
      _ = _ := by
        simp [hcol, Nat.mul_comm]
  · let pairs (i : Fin N) := (L i ∩ z).offDiag
    have hdisj : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint pairs := by
      intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨hi, hi', hn⟩ := Finset.mem_offDiag.mp hx
      obtain ⟨hj, hj', _⟩ := Finset.mem_offDiag.mp hy
      exact hij (uniqueLine hn (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hi').1
        (Finset.mem_inter.mp hj).1 (Finset.mem_inter.mp hj').1)
    have hcover : Finset.univ.biUnion pairs = z.offDiag := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨ha, hb, hn⟩ := Finset.mem_offDiag.mp hi
        exact Finset.mem_offDiag.mpr ⟨(Finset.mem_inter.mp ha).2, (Finset.mem_inter.mp hb).2, hn⟩
      · intro hx
        obtain ⟨ha, hb, hn⟩ := Finset.mem_offDiag.mp hx
        obtain ⟨i, hi, hi'⟩ := hline x.1 x.2 hn
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_offDiag.mpr
          ⟨Finset.mem_inter.mpr ⟨hi, ha⟩, Finset.mem_inter.mpr ⟨hi', hb⟩, hn⟩⟩
    have hcard (s : Finset (Fin N)) : s.offDiag.card = s.card * (s.card - 1) := by
      rw [Finset.offDiag_card, Nat.mul_sub, Nat.mul_one]
    simp_rw [← hcard]
    change (∑ i : Fin N, (pairs i).card) = z.offDiag.card
    rw [← Finset.card_biUnion hdisj, hcover]
