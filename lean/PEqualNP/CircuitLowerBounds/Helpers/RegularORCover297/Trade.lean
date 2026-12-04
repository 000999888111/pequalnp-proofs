import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.Block
namespace PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297
lemma blockAdj_trade {lbl1 lbl2 : Fin 4 → Bool} {r : Fin 4} (hdiff : lbl1 r ≠ lbl2 r) (s1 s2 : ℕ) :
    (if blockAdj (BlockMode.clique lbl1) s1 s2 = true then (1 : ℤ) else 0) +
    (if blockAdj (BlockMode.clique lbl2) s1 s2 = true then 1 else 0) =
    (if blockAdj (BlockMode.traded lbl1 r) s1 s2 = true then 1 else 0) +
    (if blockAdj (BlockMode.traded lbl2 r) s1 s2 = true then 1 else 0) := by
  by_cases h : s1 / 2 = s2 / 2
  · simp [blockAdj, h]
  by_cases hsw : (s1 / 2 = 0 ∧ s2 / 2 = r.val + 1) ∨ (s1 / 2 = r.val + 1 ∧ s2 / 2 = 0)
  · have hswap1 : blockAdj (BlockMode.traded lbl1 r) s1 s2 = blockAdj (BlockMode.clique lbl2) s1 s2 := by
      simp only [blockAdj, h, ↓reduceIte, hsw, blockTag, bitOf]
      rcases hsw with ⟨h0, hr⟩ | ⟨hr, h0⟩
      · simp only [h0, hr, ↓reduceIte, Nat.add_sub_cancel, r.isLt]
        cases decide (s1 % 2 = 1) <;> cases decide (s2 % 2 = 1) <;>
          cases hl1 : lbl1 r <;> cases hl2 : lbl2 r <;> simp_all
      · simp only [h0, hr, ↓reduceIte, Nat.add_sub_cancel, r.isLt]
        cases decide (s1 % 2 = 1) <;> cases decide (s2 % 2 = 1) <;>
          cases hl1 : lbl1 r <;> cases hl2 : lbl2 r <;> simp_all
    have hswap2 : blockAdj (BlockMode.traded lbl2 r) s1 s2 = blockAdj (BlockMode.clique lbl1) s1 s2 := by
      simp only [blockAdj, h, ↓reduceIte, hsw, blockTag, bitOf]
      rcases hsw with ⟨h0, hr⟩ | ⟨hr, h0⟩
      · simp only [h0, hr, ↓reduceIte, Nat.add_sub_cancel, r.isLt]
        cases decide (s1 % 2 = 1) <;> cases decide (s2 % 2 = 1) <;>
          cases hl1 : lbl1 r <;> cases hl2 : lbl2 r <;> simp_all
      · simp only [h0, hr, ↓reduceIte, Nat.add_sub_cancel, r.isLt]
        cases decide (s1 % 2 = 1) <;> cases decide (s2 % 2 = 1) <;>
          cases hl1 : lbl1 r <;> cases hl2 : lbl2 r <;> simp_all
    rw [hswap1, hswap2, add_comm]
  · simp only [blockAdj, if_neg h, if_neg hsw]

lemma blockAdj_traded_no_K5 (lbl : Fin 4 → Bool) (r : Fin 4) (T : Finset (Fin 10))
    (hclq : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → blockAdj (BlockMode.traded lbl r) u.val v.val = true) :
    T.card ≤ 4 := by
  let π : Fin 10 → Fin 5 := fun s => ⟨s.val / 2, by omega⟩
  have hinj : Set.InjOn π (T : Set (Fin 10)) := by
    intro a ha b hb heq
    by_contra hab
    have hdiv : a.val / 2 = b.val / 2 := congrArg Fin.val heq
    have := hclq a ha b hb hab
    simp [blockAdj, hdiv] at this
  have hle5 : T.card ≤ 5 := by
    calc T.card = (T.image π).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_univ _
      _ = 5 := by simp
  by_contra hgt
  have hcard5 : T.card = 5 := by omega
  have hsurj : T.image π = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_image_of_injOn hinj, hcard5]; simp
  have hex : ∀ p : Fin 5, ∃ u ∈ T, u.val / 2 = p.val := by
    intro p
    rcases Finset.mem_image.mp (hsurj ▸ Finset.mem_univ p) with ⟨u, hu, hpu⟩
    exact ⟨u, hu, congrArg Fin.val hpu⟩
  obtain ⟨v0, hv0, h0⟩ := hex ⟨0, by omega⟩
  obtain ⟨vr, hvr, hr⟩ := hex ⟨r.val + 1, by omega⟩
  change v0.val / 2 = 0 at h0
  change vr.val / 2 = r.val + 1 at hr
  let qj : Fin 5 := if r.val = 0 then ⟨2, by omega⟩ else ⟨1, by omega⟩
  have hqj0 : qj.val ≠ 0 := by dsimp [qj]; split_ifs <;> omega
  have hqjr : qj.val ≠ r.val + 1 := by dsimp [qj]; split_ifs <;> omega
  obtain ⟨vj, hvj, hj⟩ := hex qj
  have h0j : v0 ≠ vj := fun h => hqj0 (by rw [← hj, ← h, h0])
  have hjr : vj ≠ vr := fun h => hqjr (by rw [← hj, h, hr])
  have h0r : v0 ≠ vr := by
    intro he
    have e := congrArg (fun q : Fin 10 => q.val / 2) he
    change v0.val / 2 = vr.val / 2 at e
    omega
  have ha0j := hclq v0 hv0 vj hvj h0j
  have hajr := hclq vj hvj vr hvr hjr
  have ha0r := hclq v0 hv0 vr hvr h0r
  have e0j : blockTag lbl v0.val = blockTag lbl vj.val := by
    simp [blockAdj, h0, hj, hqj0.symm, hqjr] at ha0j; exact ha0j
  have ejr : blockTag lbl vj.val = blockTag lbl vr.val := by
    simp [blockAdj, hj, hr, hqj0, hqjr] at hajr; exact hajr
  have e0r : blockTag lbl v0.val ≠ blockTag lbl vr.val := by
    simp [blockAdj, h0, hr] at ha0r; exact ha0r
  exact e0r (e0j.trans ejr)


end PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297
