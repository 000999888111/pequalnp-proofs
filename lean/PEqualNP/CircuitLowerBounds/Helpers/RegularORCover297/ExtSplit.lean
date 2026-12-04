import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.ExtDefs

namespace PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297

open Finset

lemma ext_degree_split {t : ℕ} (ht : 1 ≤ t) {j1 u1 : ℕ} (hj1 : j1 < dVal t) (hu1 : u1 < MVal t) :
    ((Finset.range (dVal t) ×ˢ Finset.range (MVal t)).filter
      (fun p => extAdj t j1 u1 p.1 p.2 = true)).card =
    ((Finset.range (LVal t)).filter (fun y => extFwd t (j1 % 3) (extIdx t j1 u1) y = true)).card + ((Finset.range (LVal t)).filter (fun x => extFwd t ((j1 % 3 + 2) % 3) x (extIdx t j1 u1) = true)).card := by
  have hd3 := d3_pos t
  have hd_eq := d_eq_three_d3 ht
  have hL_pos : 0 < LVal t := by have := q_lt_L ht; omega
  have hqL := q_lt_L ht
  have hhq := h_lt_q ht
  have h2hL := two_h_lt_L ht
  let a1 : ℕ := j1 % 3
  let x1 : ℕ := extIdx t j1 u1
  have hx1 : x1 < LVal t := extIdx_lt ht hj1 hu1
  let toPair : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 % 3, extIdx t p.1 p.2)
  let fromPair : ℕ × ℕ → ℕ × ℕ := fun q => (3 * (q.2 % d3Val t) + q.1, q.2 / d3Val t)
  have hleft : ∀ p, p.1 < dVal t → p.2 < MVal t → fromPair (toPair p) = p := by
    intro p hp1 _
    have hj3 : p.1 / 3 < d3Val t := by omega
    apply Prod.ext <;> dsimp [toPair, fromPair, extIdx]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj3]; omega
    · rw [Nat.mul_add_div (show 0 < d3Val t by omega), Nat.div_eq_of_lt hj3, Nat.add_zero]
  have hright : ∀ q, q.1 < 3 → q.2 < LVal t → toPair (fromPair q) = q := by
    intro q hq1 _
    apply Prod.ext <;> dsimp [toPair, fromPair, extIdx]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hq1]
    · have hdiv : (3 * (q.2 % d3Val t) + q.1) / 3 = q.2 % d3Val t := by omega
      rw [hdiv]; exact Nat.div_add_mod q.2 (d3Val t)
  let S3L := (Finset.range 3 ×ˢ Finset.range (LVal t)).filter (fun q =>
    ((a1 + 1) % 3 = q.1 ∧ extFwd t a1 x1 q.2 = true) ∨
    ((q.1 + 1) % 3 = a1 ∧ extFwd t q.1 q.2 x1 = true))
  have hcard_eq : ((Finset.range (dVal t) ×ˢ Finset.range (MVal t)).filter
        (fun p => extAdj t j1 u1 p.1 p.2 = true)).card = S3L.card := by
    refine Finset.card_bij (fun p _ => toPair p) ?_ ?_ ?_
    · intro p hp
      have h1 := Finset.mem_filter.mp hp
      have hp1 : p.1 < dVal t := Finset.mem_range.mp (Finset.mem_product.mp h1.1).1
      have hp2 : p.2 < MVal t := Finset.mem_range.mp (Finset.mem_product.mp h1.1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), Finset.mem_range.mpr (extIdx_lt ht hp1 hp2)⟩, ?_⟩
      have h := h1.2
      change (if (a1+1)%3=p.1%3 then extFwd t a1 x1 (extIdx t p.1 p.2) else if (p.1%3+1)%3=a1 then extFwd t (p.1%3) (extIdx t p.1 p.2) x1 else false) = true at h
      by_cases h1c : (a1 + 1) % 3 = p.1 % 3
      · simp only [h1c, ↓reduceIte] at h; exact Or.inl ⟨h1c, h⟩
      · simp only [h1c, ↓reduceIte] at h
        by_cases h2c : (p.1 % 3 + 1) % 3 = a1
        · simp only [h2c, ↓reduceIte] at h; exact Or.inr ⟨h2c, h⟩
        · simp only [if_neg h2c, Bool.false_eq_true] at h
    · intro p1 hp1 p2 hp2 heq
      have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hp1).1
      have h2 := Finset.mem_product.mp (Finset.mem_filter.mp hp2).1
      rw [← hleft p1 (Finset.mem_range.mp h1.1) (Finset.mem_range.mp h1.2),
        ← hleft p2 (Finset.mem_range.mp h2.1) (Finset.mem_range.mp h2.2), heq]
    · intro q hq
      have h1 := Finset.mem_filter.mp hq
      have hq1 : q.1 < 3 := Finset.mem_range.mp (Finset.mem_product.mp h1.1).1
      have hq2 : q.2 < LVal t := Finset.mem_range.mp (Finset.mem_product.mp h1.1).2
      have hfp1 : (fromPair q).1 < dVal t := by
        dsimp [fromPair]; have := Nat.mod_lt q.2 (show 0 < d3Val t by omega); omega
      have hfp2 : (fromPair q).2 < MVal t := div_lt_of_mul (show 0 < d3Val t by omega) hq2
      have hr := hright q hq1 hq2
      refine ⟨fromPair q, ?_, hr⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hfp1, Finset.mem_range.mpr hfp2⟩, ?_⟩
      have ha_eq : (fromPair q).1 % 3 = q.1 := congrArg Prod.fst hr
      have hx_eq : extIdx t (fromPair q).1 (fromPair q).2 = q.2 := congrArg Prod.snd hr
      dsimp [extAdj]; rw [ha_eq, hx_eq]
      change (if (a1+1)%3=q.1 then extFwd t a1 x1 q.2 else if (q.1+1)%3=a1 then extFwd t q.1 q.2 x1 else false) = true
      rcases h1.2 with ⟨h1c, hf⟩ | ⟨h2c, hb⟩
      · rw [if_pos h1c]; exact hf
      · have h1c : (a1 + 1) % 3 ≠ q.1 := by omega
        rw [if_neg h1c, if_pos h2c]; exact hb
  let fwdSet : Finset ℕ := (Finset.range (LVal t)).filter (fun y => extFwd t a1 x1 y = true)
  let aPrev : ℕ := (a1 + 2) % 3
  let bwdSet : Finset ℕ := (Finset.range (LVal t)).filter (fun x => extFwd t aPrev x x1 = true)
  have hsplit_col : S3L.card = fwdSet.card + bwdSet.card := by
    let F1 := (Finset.range 3 ×ˢ Finset.range (LVal t)).filter (fun q =>
      (a1 + 1) % 3 = q.1 ∧ extFwd t a1 x1 q.2 = true)
    let F2 := (Finset.range 3 ×ˢ Finset.range (LVal t)).filter (fun q =>
      (q.1 + 1) % 3 = a1 ∧ extFwd t q.1 q.2 x1 = true)
    have hdisj : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]; intro q h1 h2
      have c1 := (Finset.mem_filter.mp h1).2.1
      have c2 := (Finset.mem_filter.mp h2).2.1; omega
    have hun : S3L = F1 ∪ F2 := by ext q; simp only [S3L, F1, F2, Finset.mem_union, Finset.mem_filter]; tauto
    rw [hun, Finset.card_union_of_disjoint hdisj]
    have hF1 : F1.card = fwdSet.card := by
      refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
      · intro q hq
        exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2,
          (Finset.mem_filter.mp hq).2.2⟩
      · intro q1 h1 q2 h2 heq
        have c1 := (Finset.mem_filter.mp h1).2.1
        have c2 := (Finset.mem_filter.mp h2).2.1
        exact Prod.ext (by omega) heq
      · intro y hy
        exact ⟨((a1 + 1) % 3, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), (Finset.mem_filter.mp hy).1⟩,
          rfl, (Finset.mem_filter.mp hy).2⟩, rfl⟩
    have hF2 : F2.card = bwdSet.card := by
      refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
      · intro q hq
        have hm := Finset.mem_filter.mp hq
        have hq1 : q.1 < 3 := Finset.mem_range.mp (Finset.mem_product.mp hm.1).1
        have hcol : q.1 = aPrev := by dsimp [aPrev, a1]; omega
        have hf := hm.2.2; rw [hcol] at hf
        exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hm.1).2, hf⟩
      · intro q1 h1 q2 h2 heq
        have hq1 : q1.1 < 3 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
        have hq2 : q2.1 < 3 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
        have c1 := (Finset.mem_filter.mp h1).2.1
        have c2 := (Finset.mem_filter.mp h2).2.1
        exact Prod.ext (by omega) heq
      · intro x hx
        have hprev : (aPrev + 1) % 3 = a1 := by dsimp [aPrev, a1]; omega
        exact ⟨(aPrev, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), (Finset.mem_filter.mp hx).1⟩,
          hprev, (Finset.mem_filter.mp hx).2⟩, rfl⟩
    rw [hF1, hF2]
  exact hcard_eq.trans hsplit_col

end PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297
