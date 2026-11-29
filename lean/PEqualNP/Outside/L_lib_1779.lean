import Mathlib

namespace PEqualNP.Outside.L_lib_1779

open Finset

structure TriDecomp (k : Nat) where
  E : Finset (Finset (Fin k))
  tri : Bool → Finset (Fin k) → Finset (Fin k)
  hEne : E.Nonempty
  hEcard : ∀ e ∈ E, e.card = 2
  htri : ∀ b e, e ∈ E → (tri b e).card = 3 ∧ e ⊆ tri b e ∧
    ∀ f : Finset (Fin k), f.card = 2 → f ⊆ tri b e → f ∈ E ∧ tri b f = tri b e
  hdiff : ∀ e ∈ E, tri false e ≠ tri true e
  hdeg : ∀ v : Fin k, 6 ≤ (E.filter (fun e => v ∈ e)).card

def TriDecomp.hole {k : Nat} (D : TriDecomp k) (x : Finset (Fin k)) : Prop :=
  x = ∅ ∨ x.card = 1 ∨ ∃ e ∈ D.E,
    x = D.tri false e ∨ x = D.tri true e ∨ x = D.tri false e ∪ D.tri true e

def TriDecomp.fits {k : Nat} (D : TriDecomp k) (m : Finset (Fin k) → Finset (Fin k)) : Prop :=
  ∀ x y : Finset (Fin k), ¬ D.hole x → ¬ D.hole y → x ≠ y →
    ∃ j ∈ m x, j ∈ m y ∧ (j ∈ x ↔ j ∉ y)

def TriDecomp.score {k : Nat} (D : TriDecomp k) (a b : Nat) (m : Finset (Fin k) → Finset (Fin k)) : Nat :=
  a * (D.E.filter (fun e => (m e).card < k)).card +
  b * (D.E.filter (fun e => (m e).card + 2 ≤ k)).card

def TriDecomp.tris {k : Nat} (D : TriDecomp k) (b : Bool) : Finset (Finset (Fin k)) :=
  D.E.image (D.tri b)

lemma TriDecomp.tri_union_card {k : Nat} (D : TriDecomp k) {e : Finset (Fin k)} (he : e ∈ D.E) :
    (D.tri false e ∪ D.tri true e).card = 4 := by
  have h0 := D.htri false e he
  have h1 := D.htri true e he
  have hne := D.hdiff e he
  have hinter_sub : e ⊆ D.tri false e ∩ D.tri true e := subset_inter h0.2.1 h1.2.1
  have hinter_le : (D.tri false e ∩ D.tri true e).card ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ (D.tri false e ∩ D.tri true e).card := by omega
    have heq0 : D.tri false e ∩ D.tri true e = D.tri false e :=
      eq_of_subset_of_card_le inter_subset_left (by omega)
    have heq1 : D.tri false e ∩ D.tri true e = D.tri true e :=
      eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (heq0.symm.trans heq1)
  have hinter_ge : 2 ≤ (D.tri false e ∩ D.tri true e).card := by
    have := card_le_card hinter_sub; rw [D.hEcard e he] at this; exact this
  have hcu := card_union_add_card_inter (D.tri false e) (D.tri true e)
  omega

lemma TriDecomp.not_hole_of_card_two {k : Nat} (D : TriDecomp k) {x : Finset (Fin k)} (hx : x.card = 2) :
    ¬ D.hole x := by
  rintro (rfl | h1 | ⟨e, he, h | h | h⟩)
  · simp at hx
  · omega
  · have := (D.htri false e he).1; rw [← h] at this; omega
  · have := (D.htri true e he).1; rw [← h] at this; omega
  · have := D.tri_union_card he; rw [← h] at this; omega

lemma TriDecomp.tri_sdiff_card {k : Nat} (D : TriDecomp k) (b : Bool) {e : Finset (Fin k)} (he : e ∈ D.E) :
    (D.tri b e \ e).card = 1 := by
  have h1 := D.htri b e he
  rw [card_sdiff_of_subset h1.2.1, h1.1, D.hEcard e he]

lemma TriDecomp.tri_fiber_card {k : Nat} (D : TriDecomp k) (b : Bool) {τ : Finset (Fin k)}
    (hτ : τ ∈ D.tris b) :
    (D.E.filter (fun e => D.tri b e = τ)).card = 3 := by
  obtain ⟨e0, he0, rfl⟩ := mem_image.mp hτ
  have htri0 := D.htri b e0 he0
  have heq : D.E.filter (fun e => D.tri b e = D.tri b e0) = powersetCard 2 (D.tri b e0) := by
    ext f
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨hfE, hftri⟩
      exact ⟨hftri ▸ (D.htri b f hfE).2.1, D.hEcard f hfE⟩
    · rintro ⟨hfsub, hfcard⟩
      exact htri0.2.2 f hfcard hfsub
  rw [heq, card_powersetCard, htri0.1]
  decide

lemma TriDecomp.tris_card {k : Nat} (D : TriDecomp k) (b : Bool) :
    3 * (D.tris b).card = D.E.card := by
  have hpart : D.E.card = (D.tris b).sum (fun τ => (D.E.filter (fun e => D.tri b e = τ)).card) := by
    rw [← card_biUnion]
    · congr 1; ext e
      simp only [mem_biUnion, mem_filter, TriDecomp.tris, mem_image]
      constructor
      · intro he; exact ⟨D.tri b e, ⟨e, he, rfl⟩, he, rfl⟩
      · rintro ⟨_, _, he, _⟩; exact he
    · intro τ1 _ τ2 _ hne
      dsimp only [Function.onFun]
      rw [disjoint_left]
      intro e h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [hpart]
  have hsum : (D.tris b).sum (fun τ => (D.E.filter (fun e => D.tri b e = τ)).card) =
      (D.tris b).sum (fun _ => 3) :=
    sum_congr rfl (fun τ hτ => D.tri_fiber_card b hτ)
  rw [hsum, sum_const, smul_eq_mul, mul_comm]

lemma TriDecomp.tris_card_eq_div {k : Nat} (D : TriDecomp k) (b : Bool) :
    (D.tris b).card = D.E.card / 3 := by
  have h := D.tris_card b
  omega

lemma TriDecomp.omit_subset {k : Nat} (D : TriDecomp k) {m : Finset (Fin k) → Finset (Fin k)}
    (hm : D.fits m) {e : Finset (Fin k)} (he : e ∈ D.E) :
    Finset.univ \ m e ⊆ D.tri false e ∪ D.tri true e := by
  intro v hv
  rw [mem_sdiff] at hv
  by_contra hnot
  have hv_not_e : v ∉ e := fun hve => hnot (mem_union_left _ ((D.htri false e he).2.1 hve))
  let y := insert v e
  have hy_card : y.card = 3 := by rw [card_insert_of_notMem hv_not_e, D.hEcard e he]
  have hy_not_hole : ¬ D.hole y := by
    rintro (h0 | h1 | ⟨e', he', h | h | h⟩)
    · rw [h0] at hy_card; simp at hy_card
    · omega
    · have he_sub : e ⊆ D.tri false e' := h ▸ subset_insert v e
      have htri_eq := (D.htri false e' he').2.2 e (D.hEcard e he) he_sub
      have hv_in : v ∈ D.tri false e := htri_eq.2 ▸ h ▸ mem_insert_self v e
      exact hnot (mem_union_left _ hv_in)
    · have he_sub : e ⊆ D.tri true e' := h ▸ subset_insert v e
      have htri_eq := (D.htri true e' he').2.2 e (D.hEcard e he) he_sub
      have hv_in : v ∈ D.tri true e := htri_eq.2 ▸ h ▸ mem_insert_self v e
      exact hnot (mem_union_right _ hv_in)
    · have := D.tri_union_card he'; rw [← h] at this; omega
  have hne : e ≠ y := fun h => by
    have := congrArg Finset.card h; rw [D.hEcard e he, hy_card] at this; omega
  obtain ⟨j, hj1, _, hsym⟩ := hm e y (D.not_hole_of_card_two (D.hEcard e he)) hy_not_hole hne
  have hjv : j = v := by
    by_contra hjne
    have hmem : j ∈ y ↔ j ∈ e := by simp [y, hjne]
    tauto
  exact hv.2 (hjv ▸ hj1)

lemma TriDecomp.omit_pure {k : Nat} (D : TriDecomp k) {m : Finset (Fin k) → Finset (Fin k)}
    (hm : D.fits m) {e : Finset (Fin k)} (he : e ∈ D.E) :
    Finset.univ \ m e ⊆ e ∨ Finset.univ \ m e ⊆ (D.tri false e ∪ D.tri true e) \ e := by
  have hsub := D.omit_subset hm he
  by_cases h1 : ∃ u ∈ e, u ∈ Finset.univ \ m e
  · left
    obtain ⟨u, hue, huO⟩ := h1
    intro t htO
    by_contra hte
    have ht_in : t ∈ D.tri false e ∪ D.tri true e := hsub htO
    have he_er : (e.erase u).card = 1 := by rw [card_erase_of_mem hue, D.hEcard e he]
    let y := insert t (e.erase u)
    have ht_not_er : t ∉ e.erase u := fun h => hte (mem_of_mem_erase h)
    have hy_card : y.card = 2 := by rw [card_insert_of_notMem ht_not_er, he_er]
    have hne : e ≠ y := fun h => hte (h ▸ mem_insert_self t _)
    obtain ⟨j, hj1, _, hsym⟩ := hm e y (D.not_hole_of_card_two (D.hEcard e he)) (D.not_hole_of_card_two hy_card) hne
    have hj_cases : j = u ∨ j = t := by
      by_contra hneither
      push Not at hneither
      have hmem : j ∈ y ↔ j ∈ e := by
        simp only [y, mem_insert, mem_erase, hneither.2, false_or, hneither.1, ne_eq, not_false_eq_true, true_and]
      tauto
    rcases hj_cases with rfl | rfl
    · exact (mem_sdiff.mp huO).2 hj1
    · exact (mem_sdiff.mp htO).2 hj1
  · right
    push Not at h1
    intro t htO
    exact mem_sdiff.mpr ⟨hsub htO, fun hte => h1 t hte htO⟩

lemma TriDecomp.omit_card_le_two {k : Nat} (D : TriDecomp k) {m : Finset (Fin k) → Finset (Fin k)}
    (hm : D.fits m) {e : Finset (Fin k)} (he : e ∈ D.E) :
    (Finset.univ \ m e).card ≤ 2 := by
  rcases D.omit_pure hm he with h | h
  · exact (card_le_card h).trans (by rw [D.hEcard e he])
  · have hsub : e ⊆ D.tri false e ∪ D.tri true e := subset_trans (D.htri false e he).2.1 subset_union_left
    have hcard : ((D.tri false e ∪ D.tri true e) \ e).card = 2 := by
      rw [card_sdiff_of_subset hsub, D.tri_union_card he, D.hEcard e he]
    exact (card_le_card h).trans (by omega)

lemma TriDecomp.upper_bound {k : Nat} (D : TriDecomp k) (a b : Nat)
    {m : Finset (Fin k) → Finset (Fin k)} (hm : D.fits m) :
    let T := D.E.card / 3
    let R := k + 2 * T
    D.score a b m ≤ max (a * R) (a * (R - (T + 1)) + b * (T + 1)) := by
  intro T R
  let O (e : Finset (Fin k)) : Finset (Fin k) := Finset.univ \ m e
  have hOcard_eq : ∀ e, (O e).card = k - (m e).card := by
    intro e
    dsimp only [O]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hE1_sum : (D.E.filter (fun e => (m e).card < k)).card +
      (D.E.filter (fun e => (m e).card + 2 ≤ k)).card = D.E.sum (fun e => (O e).card) := by
    have hterm : ∀ e ∈ D.E,
        (if (m e).card < k then 1 else 0) + (if (m e).card + 2 ≤ k then 1 else 0) = (O e).card := by
      intro e he
      have hle2 : (O e).card ≤ 2 := D.omit_card_le_two hm he
      have hcard := hOcard_eq e
      have hmle : (m e).card ≤ k := by simpa using card_le_univ (m e)
      split_ifs <;> omega
    rw [card_filter, card_filter, ← sum_add_distrib]
    exact sum_congr rfl hterm
  let EV := D.E.filter (fun e => (O e).Nonempty ∧ O e ⊆ e)
  let ET := D.E.filter (fun e => (O e).Nonempty ∧ O e ⊆ (D.tri false e ∪ D.tri true e) \ e)
  have hEV_sum : EV.sum (fun e => (O e).card) ≤ k := by
    let pairs := EV.biUnion (fun e => (O e).image (fun v => (e, v)))
    have hpc : pairs.card = EV.sum (fun e => (O e).card) := by
      rw [card_biUnion]
      · exact sum_congr rfl (fun e _ => card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2))
      · intro e1 _ e2 _ hne
        dsimp only [Function.onFun]
        rw [disjoint_left]
        intro p h1 h2
        obtain ⟨_, _, rfl⟩ := mem_image.mp h1
        obtain ⟨_, _, h2'⟩ := mem_image.mp h2
        exact hne (Prod.mk.inj h2').1.symm
    let other : Finset (Fin k) × Fin k → Fin k := fun p =>
      if h : (p.1.erase p.2).Nonempty then (p.1.erase p.2).min' h else p.2
    have hother_mem : ∀ p ∈ pairs, other p ∈ p.1 ∧ other p ≠ p.2 ∧ p.1 = {other p, p.2} := by
      intro p hp
      obtain ⟨e, he, hp'⟩ := mem_biUnion.mp hp
      obtain ⟨v, hvO, rfl⟩ := mem_image.mp hp'
      have heE : e ∈ D.E := (mem_filter.mp he).1
      have hv_in : v ∈ e := (mem_filter.mp he).2.2 hvO
      have her_card : (e.erase v).card = 1 := by rw [card_erase_of_mem hv_in, D.hEcard e heE]
      have her_ne : (e.erase v).Nonempty := card_pos.mp (by omega)
      have hmin_mem : (e.erase v).min' her_ne ∈ e.erase v := min'_mem _ her_ne
      have hoth : other (e, v) = (e.erase v).min' her_ne := by
        dsimp only [other]; rw [dite_eq_left_of_eq_true (eq_true her_ne)]
      rw [hoth]
      refine ⟨mem_of_mem_erase hmin_mem, ne_of_mem_erase hmin_mem, ?_⟩
      obtain ⟨w, hw⟩ := card_eq_one.mp her_card
      have hmin_w : (e.erase v).min' her_ne = w := by
        have hm' : (e.erase v).min' her_ne ∈ ({w} : Finset (Fin k)) := by rw [← hw]; exact hmin_mem
        exact mem_singleton.mp hm'
      rw [hmin_w]
      have := insert_erase hv_in
      rw [hw] at this
      rw [← this, pair_comm]
    have hother_inj : Set.InjOn other pairs := by
      intro p1 hp1 p2 hp2 heq
      obtain ⟨h1m, h1ne, h1e⟩ := hother_mem p1 hp1
      obtain ⟨h2m, h2ne, h2e⟩ := hother_mem p2 hp2
      by_contra hne
      have hp1E : p1.1 ∈ D.E := by
        obtain ⟨e, he, hp'⟩ := mem_biUnion.mp hp1
        obtain ⟨v, _, hv⟩ := mem_image.mp hp'
        rw [← hv]; exact (mem_filter.mp he).1
      have hp2E : p2.1 ∈ D.E := by
        obtain ⟨e, he, hp'⟩ := mem_biUnion.mp hp2
        obtain ⟨v, _, hv⟩ := mem_image.mp hp'
        rw [← hv]; exact (mem_filter.mp he).1
      have hp1O : p1.2 ∈ O p1.1 := by
        obtain ⟨e, _, hp'⟩ := mem_biUnion.mp hp1
        obtain ⟨v, hvO, hv⟩ := mem_image.mp hp'
        rw [← hv]; exact hvO
      have hp2O : p2.2 ∈ O p2.1 := by
        obtain ⟨e, _, hp'⟩ := mem_biUnion.mp hp2
        obtain ⟨v, hvO, hv⟩ := mem_image.mp hp'
        rw [← hv]; exact hvO
      have h12ne : p1.1 ≠ p2.1 := by
        intro he12
        apply hne
        have hv12 : p1.2 = p2.2 := by
          have : ({other p1, p1.2} : Finset (Fin k)) = {other p1, p2.2} := by
            rw [← h1e, heq, ← h2e, he12]
          have hm1 : p1.2 ∈ ({other p1, p2.2} : Finset (Fin k)) := this ▸ mem_insert_of_mem (mem_singleton_self _)
          simp only [mem_insert, mem_singleton] at hm1
          rcases hm1 with h | h
          · exact absurd h.symm h1ne
          · exact h
        exact Prod.ext he12 hv12
      obtain ⟨j, hj1, hj2, hsym⟩ := hm p1.1 p2.1
        (D.not_hole_of_card_two (D.hEcard _ hp1E))
        (D.not_hole_of_card_two (D.hEcard _ hp2E)) h12ne
      have hj_cases : j = p1.2 ∨ j = p2.2 := by
        by_contra hneither
        push Not at hneither
        have hmem1 : j ∈ p1.1 ↔ j = other p1 := by
          rw [h1e]; simp [hneither.1]
        have hmem2 : j ∈ p2.1 ↔ j = other p1 := by
          rw [h2e, ← heq]; simp [hneither.2]
        tauto
      rcases hj_cases with rfl | rfl
      · exact (mem_sdiff.mp hp1O).2 hj1
      · exact (mem_sdiff.mp hp2O).2 hj2
    have hcard_le : pairs.card ≤ k := by
      have := card_le_univ (pairs.image other)
      rw [card_image_of_injOn hother_inj, Fintype.card_fin] at this
      exact this
    omega
  have htri_at_most_one : ∀ b : Bool,
      (D.E.filter (fun e => (D.tri b e \ e) ⊆ O e)).card ≤ T := by
    intro b
    let S := D.E.filter (fun e => (D.tri b e \ e) ⊆ O e)
    have hinj : Set.InjOn (D.tri b) S := by
      intro e1 he1 e2 he2 htri_eq
      by_contra hne
      have he1E := (mem_filter.mp he1).1
      have he2E := (mem_filter.mp he2).1
      have he1O := (mem_filter.mp he1).2
      have he2O := (mem_filter.mp he2).2
      obtain ⟨j, hj1, hj2, hsym⟩ := hm e1 e2
        (D.not_hole_of_card_two (D.hEcard _ he1E))
        (D.not_hole_of_card_two (D.hEcard _ he2E)) hne
      by_cases hj_in1 : j ∈ e1
      · have hj_not2 : j ∉ e2 := hsym.mp hj_in1
        have hj_tri2 : j ∈ D.tri b e2 := htri_eq ▸ (D.htri b e1 he1E).2.1 hj_in1
        have hjO2 : j ∈ O e2 := he2O (mem_sdiff.mpr ⟨hj_tri2, hj_not2⟩)
        exact (mem_sdiff.mp hjO2).2 hj2
      · have hj_in2 : j ∈ e2 := by
          by_contra hnot2; exact hj_in1 (hsym.mpr hnot2)
        have hj_tri1 : j ∈ D.tri b e1 := htri_eq.symm ▸ (D.htri b e2 he2E).2.1 hj_in2
        have hjO1 : j ∈ O e1 := he1O (mem_sdiff.mpr ⟨hj_tri1, hj_in1⟩)
        exact (mem_sdiff.mp hjO1).2 hj1
    have hsub : S.image (D.tri b) ⊆ D.tris b := by
      intro τ hτ
      obtain ⟨e, he, rfl⟩ := mem_image.mp hτ
      exact mem_image.mpr ⟨e, (mem_filter.mp he).1, rfl⟩
    have hc := card_le_card hsub
    rw [card_image_of_injOn hinj, D.tris_card_eq_div b] at hc
    exact hc
  have hET_sum : ET.sum (fun e => (O e).card) ≤ 2 * T := by
    have hterm : ∀ e ∈ ET, (O e).card ≤
        (if D.tri false e \ e ⊆ O e then 1 else 0) + (if D.tri true e \ e ⊆ O e then 1 else 0) := by
      intro e he
      have heE := (mem_filter.mp he).1
      have hesub := (mem_filter.mp he).2.2
      obtain ⟨t0, ht0⟩ := card_eq_one.mp (D.tri_sdiff_card false heE)
      obtain ⟨t1, ht1⟩ := card_eq_one.mp (D.tri_sdiff_card true heE)
      have hunion_sdiff : (D.tri false e ∪ D.tri true e) \ e = {t0, t1} := by
        rw [union_sdiff_distrib, ht0, ht1]
        ext x; simp
      have hOsub : O e ⊆ {t0, t1} := hunion_sdiff ▸ hesub
      have h0iff : (D.tri false e \ e ⊆ O e) ↔ t0 ∈ O e := by rw [ht0]; simp
      have h1iff : (D.tri true e \ e ⊆ O e) ↔ t1 ∈ O e := by rw [ht1]; simp
      simp only [h0iff, h1iff]
      by_cases h0 : t0 ∈ O e <;> by_cases h1 : t1 ∈ O e
      · have := card_le_card hOsub
        have h2 : ({t0, t1} : Finset (Fin k)).card ≤ 2 := card_le_two
        simp only [h0, h1, ite_true]; omega
      · have hsub0 : O e ⊆ {t0} := by
          intro x hx; have := hOsub hx; simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl
          · exact mem_singleton_self _
          · exact absurd hx h1
        have := card_le_card hsub0; simp only [card_singleton] at this
        simp only [h0, h1, ite_true, ite_false]; omega
      · have hsub1 : O e ⊆ {t1} := by
          intro x hx; have := hOsub hx; simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl
          · exact absurd hx h0
          · exact mem_singleton_self _
        have := card_le_card hsub1; simp only [card_singleton] at this
        simp only [h0, h1, ite_true, ite_false]; omega
      · have h0e : O e = ∅ := by
          ext x; simp only [notMem_empty, iff_false]
          intro hx; have := hOsub hx; simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl
          · exact h0 hx
          · exact h1 hx
        rw [h0e, card_empty]; simp
    calc ET.sum (fun e => (O e).card)
        ≤ ET.sum (fun e => (if D.tri false e \ e ⊆ O e then 1 else 0) +
            (if D.tri true e \ e ⊆ O e then 1 else 0)) := sum_le_sum hterm
      _ = ET.sum (fun e => if D.tri false e \ e ⊆ O e then 1 else 0) +
          ET.sum (fun e => if D.tri true e \ e ⊆ O e then 1 else 0) := sum_add_distrib
      _ ≤ D.E.sum (fun e => if D.tri false e \ e ⊆ O e then 1 else 0) +
          D.E.sum (fun e => if D.tri true e \ e ⊆ O e then 1 else 0) :=
            Nat.add_le_add (sum_le_sum_of_subset (filter_subset _ _))
              (sum_le_sum_of_subset (filter_subset _ _))
      _ = (D.E.filter (fun e => D.tri false e \ e ⊆ O e)).card +
          (D.E.filter (fun e => D.tri true e \ e ⊆ O e)).card := by rw [card_filter, card_filter]
      _ ≤ T + T := Nat.add_le_add (htri_at_most_one false) (htri_at_most_one true)
      _ = 2 * T := by omega
  have hsum_R : D.E.sum (fun e => (O e).card) ≤ R := by
    have hdisj : Disjoint EV ET := by
      rw [disjoint_left]
      intro e h1 h2
      obtain ⟨v, hv⟩ := (mem_filter.mp h1).2.1
      have hve := (mem_filter.mp h1).2.2 hv
      have hvne := (mem_sdiff.mp ((mem_filter.mp h2).2.2 hv)).2
      exact hvne hve
    have hsub : D.E.filter (fun e => (O e).Nonempty) ⊆ EV ∪ ET := by
      intro e he
      rw [mem_filter] at he
      rcases D.omit_pure hm he.1 with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨he.1, he.2, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨he.1, he.2, h⟩)
    have hEq : D.E.sum (fun e => (O e).card) =
        (D.E.filter (fun e => (O e).Nonempty)).sum (fun e => (O e).card) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro e he hnot
      rw [mem_filter] at hnot
      have h0 : O e = ∅ := not_nonempty_iff_eq_empty.mp (fun h => hnot ⟨he, h⟩)
      rw [h0, card_empty]
    calc D.E.sum (fun e => (O e).card)
        = (D.E.filter (fun e => (O e).Nonempty)).sum (fun e => (O e).card) := hEq
      _ ≤ (EV ∪ ET).sum (fun e => (O e).card) := sum_le_sum_of_subset hsub
      _ = EV.sum (fun e => (O e).card) + ET.sum (fun e => (O e).card) := sum_union hdisj
      _ ≤ k + 2 * T := Nat.add_le_add hEV_sum hET_sum
  have hN2_le : (D.E.filter (fun e => (m e).card + 2 ≤ k)).card ≤ T + 1 := by
    let E2 := D.E.filter (fun e => (m e).card + 2 ≤ k)
    let E2V := E2.filter (fun e => O e ⊆ e)
    let E2T := E2.filter (fun e => D.tri false e \ e ⊆ O e)
    have hE2_sub : E2 ⊆ E2V ∪ E2T := by
      intro e he
      have heE := (mem_filter.mp he).1
      have hcard2 : (O e).card = 2 := by
        have h1 : (O e).card ≤ 2 := D.omit_card_le_two hm heE
        have h2 := hOcard_eq e
        have h3 := (mem_filter.mp he).2
        omega
      rcases D.omit_pure hm heE with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨he, h⟩)
      · have hsub_all : e ⊆ D.tri false e ∪ D.tri true e :=
          subset_trans (D.htri false e heE).2.1 subset_union_left
        have hsd_card : ((D.tri false e ∪ D.tri true e) \ e).card = 2 := by
          rw [card_sdiff_of_subset hsub_all, D.tri_union_card heE, D.hEcard e heE]
        have hOeq : O e = (D.tri false e ∪ D.tri true e) \ e :=
          eq_of_subset_of_card_le h (by omega)
        have hsub0 : D.tri false e \ e ⊆ O e := by
          rw [hOeq]; exact sdiff_subset_sdiff subset_union_left subset_rfl
        exact mem_union_right _ (mem_filter.mpr ⟨he, hsub0⟩)
    have hE2V_le1 : E2V.card ≤ 1 := by
      rw [card_le_one]
      intro e1 he1 e2 he2
      by_contra hne
      have he1E := (mem_filter.mp (mem_filter.mp he1).1).1
      have he2E := (mem_filter.mp (mem_filter.mp he2).1).1
      have hO1_eq : O e1 = e1 := by
        have h1 := (mem_filter.mp he1).2
        have h2 := hOcard_eq e1
        have h3 := (mem_filter.mp (mem_filter.mp he1).1).2
        exact eq_of_subset_of_card_le h1 (by rw [D.hEcard e1 he1E]; omega)
      have hO2_eq : O e2 = e2 := by
        have h1 := (mem_filter.mp he2).2
        have h2 := hOcard_eq e2
        have h3 := (mem_filter.mp (mem_filter.mp he2).1).2
        exact eq_of_subset_of_card_le h1 (by rw [D.hEcard e2 he2E]; omega)
      obtain ⟨j, hj1, hj2, hsym⟩ := hm e1 e2
        (D.not_hole_of_card_two (D.hEcard _ he1E))
        (D.not_hole_of_card_two (D.hEcard _ he2E)) hne
      by_cases hj_in1 : j ∈ e1
      · have hjO1 : j ∈ O e1 := by rw [hO1_eq]; exact hj_in1
        exact (mem_sdiff.mp hjO1).2 hj1
      · have hj_in2 : j ∈ e2 := by by_contra h; exact hj_in1 (hsym.mpr h)
        have hjO2 : j ∈ O e2 := by rw [hO2_eq]; exact hj_in2
        exact (mem_sdiff.mp hjO2).2 hj2
    have hE2T_leT : E2T.card ≤ T := by
      have hsub : E2T ⊆ D.E.filter (fun e => D.tri false e \ e ⊆ O e) := by
        intro e he
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩
      exact (card_le_card hsub).trans (htri_at_most_one false)
    calc E2.card ≤ (E2V ∪ E2T).card := card_le_card hE2_sub
      _ ≤ E2V.card + E2T.card := card_union_le _ _
      _ ≤ T + 1 := by omega
  have hT1_le_R : T + 1 ≤ R := by
    obtain ⟨e0, he0⟩ := D.hEne
    have hk_pos : 0 < k := by
      have h2 := D.hEcard e0 he0
      have hle : e0.card ≤ k := by simpa using card_le_univ e0
      omega
    dsimp only [R]; omega
  let N1 := (D.E.filter (fun e => (m e).card < k)).card
  let N2 := (D.E.filter (fun e => (m e).card + 2 ≤ k)).card
  have h1 : N1 + N2 ≤ R := by dsimp only [N1, N2]; omega
  have h2 : N2 ≤ T + 1 := hN2_le
  show a * N1 + b * N2 ≤ max (a * R) (a * (R - (T + 1)) + b * (T + 1))
  by_cases hab : b ≤ a
  · refine le_trans ?_ (le_max_left _ _)
    have hbmul : b * N2 ≤ a * N2 := Nat.mul_le_mul_right N2 hab
    have hamul : a * (N1 + N2) ≤ a * R := Nat.mul_le_mul_left a h1
    linarith
  · refine le_trans ?_ (le_max_right _ _)
    have hN1_le : N1 ≤ R - N2 := by omega
    have h1' : a * N1 + b * N2 ≤ a * (R - N2) + b * N2 := by
      exact Nat.add_le_add_right (Nat.mul_le_mul_left a hN1_le) _
    have hN2_le_R : N2 ≤ R := by omega
    zify [hT1_le_R, hN2_le_R] at h1' ⊢
    nlinarith

lemma TriDecomp.fits_of_omit {k : Nat} (D : TriDecomp k) (O : Finset (Fin k) → Finset (Fin k))
    (hO_nonedge : ∀ x, x ∉ D.E → O x = ∅)
    (hO_valid : ∀ e ∈ D.E, O e ⊆ e ∨ O e ⊆ (D.tri false e ∪ D.tri true e) \ e)
    (hO_edges : ∀ e1 ∈ D.E, ∀ e2 ∈ D.E, e1 ≠ e2 →
      ∃ j, j ∉ O e1 ∧ j ∉ O e2 ∧ (j ∈ e1 ↔ j ∉ e2)) :
    D.fits (fun x => Finset.univ \ O x) := by
  intro x y hx hy hne
  dsimp only
  by_cases hxE : x ∈ D.E
  · by_cases hyE : y ∈ D.E
    · obtain ⟨j, hj1, hj2, hsym⟩ := hO_edges x hxE y hyE hne
      exact ⟨j, mem_sdiff.mpr ⟨mem_univ _, hj1⟩, mem_sdiff.mpr ⟨mem_univ _, hj2⟩, hsym⟩
    · rw [hO_nonedge y hyE]
      suffices ∃ j, j ∉ O x ∧ (j ∈ x ↔ j ∉ y) by
        obtain ⟨j, hj1, hsym⟩ := this
        exact ⟨j, mem_sdiff.mpr ⟨mem_univ _, hj1⟩, mem_sdiff.mpr ⟨mem_univ _, notMem_empty _⟩, hsym⟩
      rcases hO_valid x hxE with hV | hT
      · by_contra hall
        push Not at hall
        have hy_sub : y ⊆ x := by
          intro j hjy
          by_contra hjx
          have := hall j (fun hO => hjx (hV hO)); tauto
        have hy_ssub : y ⊂ x := Finset.ssubset_iff_subset_ne.mpr ⟨hy_sub, hne.symm⟩
        have hy_lt : y.card < 2 := by rw [← D.hEcard x hxE]; exact card_lt_card hy_ssub
        by_cases hy0 : y.card = 0
        · exact hy (Or.inl (card_eq_zero.mp hy0))
        · exact hy (Or.inr (Or.inl (by omega)))
      · by_contra hall
        push Not at hall
        have hx_sub : x ⊆ y := by
          intro j hjx
          by_contra hjy
          have := hall j (fun hO => (mem_sdiff.mp (hT hO)).2 hjx); tauto
        have hy_sub : y ⊆ D.tri false x ∪ D.tri true x := by
          intro j hjy
          by_cases hjx : j ∈ x
          · exact mem_union_left _ ((D.htri false x hxE).2.1 hjx)
          · by_contra hnot
            have := hall j (fun hO => hnot (mem_sdiff.mp (hT hO)).1); tauto
        have hy_card_gt : 2 < y.card := by
          rw [← D.hEcard x hxE]
          exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hx_sub, hne⟩)
        have hy_card_le : y.card ≤ 4 := by
          have := card_le_card hy_sub; rw [D.tri_union_card hxE] at this; exact this
        by_cases hy4 : y.card = 4
        · have hy_eq : y = D.tri false x ∪ D.tri true x :=
            eq_of_subset_of_card_le hy_sub (by rw [D.tri_union_card hxE, hy4])
          exact hy (Or.inr (Or.inr ⟨x, hxE, Or.inr (Or.inr hy_eq)⟩))
        · have hy3 : y.card = 3 := by omega
          have hysdiff : (y \ x).card = 1 := by
            rw [card_sdiff_of_subset hx_sub, hy3, D.hEcard x hxE]
          obtain ⟨v, hv⟩ := card_eq_one.mp hysdiff
          have hv_in : v ∈ y \ x := hv ▸ mem_singleton_self v
          have hv_u : v ∈ D.tri false x ∪ D.tri true x := hy_sub (mem_sdiff.mp hv_in).1
          have hv_notx : v ∉ x := (mem_sdiff.mp hv_in).2
          have hy_eq : y = insert v x := by
            ext u
            simp only [mem_insert]
            by_cases hux : u ∈ x
            · simp [hux, hx_sub hux]
            · constructor
              · intro huy
                have : u ∈ y \ x := mem_sdiff.mpr ⟨huy, hux⟩
                rw [hv, mem_singleton] at this; exact Or.inl this
              · rintro (rfl | hux')
                · exact (mem_sdiff.mp hv_in).1
                · exact absurd hux' hux
          rcases mem_union.mp hv_u with hv0 | hv1
          · have hsub0 : y ⊆ D.tri false x := by
              rw [hy_eq]; exact insert_subset_iff.mpr ⟨hv0, (D.htri false x hxE).2.1⟩
            have hy0 : y = D.tri false x :=
              eq_of_subset_of_card_le hsub0 (by rw [(D.htri false x hxE).1, hy3])
            exact hy (Or.inr (Or.inr ⟨x, hxE, Or.inl hy0⟩))
          · have hsub1 : y ⊆ D.tri true x := by
              rw [hy_eq]; exact insert_subset_iff.mpr ⟨hv1, (D.htri true x hxE).2.1⟩
            have hy1 : y = D.tri true x :=
              eq_of_subset_of_card_le hsub1 (by rw [(D.htri true x hxE).1, hy3])
            exact hy (Or.inr (Or.inr ⟨x, hxE, Or.inr (Or.inl hy1)⟩))
  · by_cases hyE : y ∈ D.E
    · rw [hO_nonedge x hxE]
      suffices ∃ j, j ∉ O y ∧ (j ∈ x ↔ j ∉ y) by
        obtain ⟨j, hj2, hsym⟩ := this
        exact ⟨j, mem_sdiff.mpr ⟨mem_univ _, notMem_empty _⟩, mem_sdiff.mpr ⟨mem_univ _, hj2⟩, hsym⟩
      rcases hO_valid y hyE with hV | hT
      · by_contra hall
        push Not at hall
        have hx_sub : x ⊆ y := by
          intro j hjx
          by_contra hjy
          have := hall j (fun hO => hjy (hV hO)); tauto
        have hx_lt : x.card < 2 := by
          rw [← D.hEcard y hyE]
          exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hx_sub, hne⟩)
        by_cases hx0 : x.card = 0
        · exact hx (Or.inl (card_eq_zero.mp hx0))
        · exact hx (Or.inr (Or.inl (by omega)))
      · by_contra hall
        push Not at hall
        have hy_sub : y ⊆ x := by
          intro j hjy
          by_contra hjx
          have := hall j (fun hO => (mem_sdiff.mp (hT hO)).2 hjy); tauto
        have hx_sub : x ⊆ D.tri false y ∪ D.tri true y := by
          intro j hjx
          by_cases hjy : j ∈ y
          · exact mem_union_left _ ((D.htri false y hyE).2.1 hjy)
          · by_contra hnot
            have := hall j (fun hO => hnot (mem_sdiff.mp (hT hO)).1); tauto
        have hx_card_gt : 2 < x.card := by
          rw [← D.hEcard y hyE]
          exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hy_sub, hne.symm⟩)
        have hx_card_le : x.card ≤ 4 := by
          have := card_le_card hx_sub; rw [D.tri_union_card hyE] at this; exact this
        by_cases hx4 : x.card = 4
        · have hx_eq : x = D.tri false y ∪ D.tri true y :=
            eq_of_subset_of_card_le hx_sub (by rw [D.tri_union_card hyE, hx4])
          exact hx (Or.inr (Or.inr ⟨y, hyE, Or.inr (Or.inr hx_eq)⟩))
        · have hx3 : x.card = 3 := by omega
          have hxsdiff : (x \ y).card = 1 := by
            rw [card_sdiff_of_subset hy_sub, hx3, D.hEcard y hyE]
          obtain ⟨v, hv⟩ := card_eq_one.mp hxsdiff
          have hv_in : v ∈ x \ y := hv ▸ mem_singleton_self v
          have hv_u : v ∈ D.tri false y ∪ D.tri true y := hx_sub (mem_sdiff.mp hv_in).1
          have hv_noty : v ∉ y := (mem_sdiff.mp hv_in).2
          have hx_eq : x = insert v y := by
            ext u
            simp only [mem_insert]
            by_cases huy : u ∈ y
            · simp [huy, hy_sub huy]
            · constructor
              · intro hux
                have : u ∈ x \ y := mem_sdiff.mpr ⟨hux, huy⟩
                rw [hv, mem_singleton] at this; exact Or.inl this
              · rintro (rfl | huy')
                · exact (mem_sdiff.mp hv_in).1
                · exact absurd huy' huy
          rcases mem_union.mp hv_u with hv0 | hv1
          · have hsub0 : x ⊆ D.tri false y := by
              rw [hx_eq]; exact insert_subset_iff.mpr ⟨hv0, (D.htri false y hyE).2.1⟩
            have hx0 : x = D.tri false y :=
              eq_of_subset_of_card_le hsub0 (by rw [(D.htri false y hyE).1, hx3])
            exact hx (Or.inr (Or.inr ⟨y, hyE, Or.inl hx0⟩))
          · have hsub1 : x ⊆ D.tri true y := by
              rw [hx_eq]; exact insert_subset_iff.mpr ⟨hv1, (D.htri true y hyE).2.1⟩
            have hx1 : x = D.tri true y :=
              eq_of_subset_of_card_le hsub1 (by rw [(D.htri true y hyE).1, hx3])
            exact hx (Or.inr (Or.inr ⟨y, hyE, Or.inr (Or.inl hx1)⟩))
    · rw [hO_nonedge x hxE, hO_nonedge y hyE]
      have hdiff_ne : ∃ j, (j ∈ x ↔ j ∉ y) := by
        by_contra hall
        push Not at hall
        apply hne
        ext j
        by_cases hjy : j ∈ y
        · have := hall j; tauto
        · have := hall j; tauto
      obtain ⟨j, hsym⟩ := hdiff_ne
      exact ⟨j, mem_sdiff.mpr ⟨mem_univ _, notMem_empty _⟩, mem_sdiff.mpr ⟨mem_univ _, notMem_empty _⟩, hsym⟩

lemma TriDecomp.no_cross_tri_conflict {k : Nat} (D : TriDecomp k)
    {e1 e2 : Finset (Fin k)} (he1 : e1 ∈ D.E) (he2 : e2 ∈ D.E) (hne : e1 ≠ e2)
    (h0ne : D.tri false e1 ≠ D.tri false e2) (h1ne : D.tri true e1 ≠ D.tri true e2) :
    ∃ j, j ∉ (D.tri false e1 ∪ D.tri true e1) \ e1 ∧
         j ∉ (D.tri false e2 ∪ D.tri true e2) \ e2 ∧
         (j ∈ e1 ↔ j ∉ e2) := by
  let O1 := (D.tri false e1 ∪ D.tri true e1) \ e1
  let O2 := (D.tri false e2 ∪ D.tri true e2) \ e2
  by_contra hall
  push Not at hall
  have hdisj_or_one : (e1 ∩ e2).card = 0 ∨ (e1 ∩ e2).card = 1 := by
    have hlt : (e1 ∩ e2).card < 2 := by
      by_contra hge
      have heq1 : e1 ∩ e2 = e1 := eq_of_subset_of_card_le inter_subset_left (by rw [D.hEcard e1 he1]; omega)
      have heq2 : e1 ∩ e2 = e2 := eq_of_subset_of_card_le inter_subset_right (by rw [D.hEcard e2 he2]; omega)
      exact hne (heq1.symm.trans heq2)
    omega
  rcases hdisj_or_one with h0 | h1
  · have hdisj : Disjoint e1 e2 := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0)
    have h2subO1 : e2 ⊆ O1 := by
      intro v hv2
      have hv1 : v ∉ e1 := disjoint_right.mp hdisj hv2
      have hbad := hall v
      have hnot2 : v ∉ O2 := fun h => (mem_sdiff.mp h).2 hv2
      by_contra hnot1
      have := hbad hnot1 hnot2; tauto
    have h1subO2 : e1 ⊆ O2 := by
      intro v hv1
      have hv2 : v ∉ e2 := disjoint_left.mp hdisj hv1
      have hbad := hall v
      have hnot1 : v ∉ O1 := fun h => (mem_sdiff.mp h).2 hv1
      by_contra hnot2
      have := hbad hnot1 hnot2; tauto
    obtain ⟨t0, ht0⟩ := card_eq_one.mp (D.tri_sdiff_card false he1)
    have ht0_O1 : t0 ∈ O1 := by
      have : t0 ∈ D.tri false e1 \ e1 := by rw [ht0]; exact mem_singleton_self t0
      exact sdiff_subset_sdiff subset_union_left subset_rfl this
    have hO1_card : O1.card = 2 := by
      rw [card_sdiff_of_subset (subset_trans (D.htri false e1 he1).2.1 subset_union_left),
          D.tri_union_card he1, D.hEcard e1 he1]
    have hO1_eq : O1 = e2 := (eq_of_subset_of_card_le h2subO1 (by rw [D.hEcard e2 he2, hO1_card])).symm
    have ht0_e2 : t0 ∈ e2 := hO1_eq ▸ ht0_O1
    have hO2_card : O2.card = 2 := by
      rw [card_sdiff_of_subset (subset_trans (D.htri false e2 he2).2.1 subset_union_left),
          D.tri_union_card he2, D.hEcard e2 he2]
    have hO2_eq : O2 = e1 := (eq_of_subset_of_card_le h1subO2 (by rw [D.hEcard e1 he1, hO2_card])).symm
    obtain ⟨s0, hs0⟩ := card_eq_one.mp (D.tri_sdiff_card false he2)
    have hs0_O2 : s0 ∈ O2 := by
      have : s0 ∈ D.tri false e2 \ e2 := by rw [hs0]; exact mem_singleton_self s0
      exact sdiff_subset_sdiff subset_union_left subset_rfl this
    have hs0_e1 : s0 ∈ e1 := hO2_eq ▸ hs0_O2
    have hne_st : s0 ≠ t0 := fun heq => disjoint_left.mp hdisj hs0_e1 (heq ▸ ht0_e2)
    let f : Finset (Fin k) := {s0, t0}
    have hf_card : f.card = 2 := card_pair hne_st
    have hf_sub1 : f ⊆ D.tri false e1 := by
      intro x hx
      simp only [f, mem_insert, mem_singleton] at hx
      rcases hx with h | h
      · rw [h]; exact (D.htri false e1 he1).2.1 hs0_e1
      · rw [h]
        have : t0 ∈ D.tri false e1 \ e1 := by rw [ht0]; exact mem_singleton_self t0
        exact (mem_sdiff.mp this).1
    have hf_sub2 : f ⊆ D.tri false e2 := by
      intro x hx
      simp only [f, mem_insert, mem_singleton] at hx
      rcases hx with h | h
      · rw [h]
        have : s0 ∈ D.tri false e2 \ e2 := by rw [hs0]; exact mem_singleton_self s0
        exact (mem_sdiff.mp this).1
      · rw [h]; exact (D.htri false e2 he2).2.1 ht0_e2
    have hf1 := (D.htri false e1 he1).2.2 f hf_card hf_sub1
    have hf2 := (D.htri false e2 he2).2.2 f hf_card hf_sub2
    exact h0ne (hf1.2.symm.trans hf2.2)
  · obtain ⟨u, hu⟩ := card_eq_one.mp h1
    have hu1 : u ∈ e1 := (mem_inter.mp (hu ▸ mem_singleton_self u)).1
    have hu2 : u ∈ e2 := (mem_inter.mp (hu ▸ mem_singleton_self u)).2
    obtain ⟨v1, hv1⟩ := card_eq_one.mp (by rw [card_erase_of_mem hu1, D.hEcard e1 he1] : (e1.erase u).card = 1)
    obtain ⟨v2, hv2⟩ := card_eq_one.mp (by rw [card_erase_of_mem hu2, D.hEcard e2 he2] : (e2.erase u).card = 1)
    have hv1_in : v1 ∈ e1 := mem_of_mem_erase (hv1 ▸ mem_singleton_self v1)
    have hv1_ne_u : v1 ≠ u := ne_of_mem_erase (hv1 ▸ mem_singleton_self v1)
    have hv2_in : v2 ∈ e2 := mem_of_mem_erase (hv2 ▸ mem_singleton_self v2)
    have hv2_ne_u : v2 ≠ u := ne_of_mem_erase (hv2 ▸ mem_singleton_self v2)
    have hv1_not2 : v1 ∉ e2 := fun h => by
      have : v1 ∈ e1 ∩ e2 := mem_inter.mpr ⟨hv1_in, h⟩
      rw [hu, mem_singleton] at this; exact hv1_ne_u this
    have hv2_not1 : v2 ∉ e1 := fun h => by
      have : v2 ∈ e1 ∩ e2 := mem_inter.mpr ⟨h, hv2_in⟩
      rw [hu, mem_singleton] at this; exact hv2_ne_u this
    have hv1_O2 : v1 ∈ O2 := by
      by_contra hnot
      have := hall v1 (fun h => (mem_sdiff.mp h).2 hv1_in) hnot; tauto
    have hv2_O1 : v2 ∈ O1 := by
      by_contra hnot
      have := hall v2 hnot (fun h => (mem_sdiff.mp h).2 hv2_in); tauto
    have he1_eq : e1 = {u, v1} := by
      have := insert_erase hu1; rw [hv1] at this; exact this.symm
    have he2_eq : e2 = {u, v2} := by
      have := insert_erase hu2; rw [hv2] at this; exact this.symm
    have htri_eq_of : ∀ b1 b2 : Bool, v2 ∈ D.tri b1 e1 → v1 ∈ D.tri b2 e2 → False := by
      intro b1 b2 hb1 hb2
      have hsub : D.tri b1 e1 ⊆ D.tri b2 e2 := by
        have h1eq : D.tri b1 e1 = {u, v1, v2} := by
          symm
          apply eq_of_subset_of_card_le
          · intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact (D.htri b1 e1 he1).2.1 hu1
            · exact (D.htri b1 e1 he1).2.1 hv1_in
            · exact hb1
          · rw [(D.htri b1 e1 he1).1]
            have hv12 : v1 ≠ v2 := fun h => hv1_not2 (h ▸ hv2_in)
            rw [card_insert_of_notMem (by simp [hv1_ne_u.symm, hv2_ne_u.symm]), card_pair hv12]
        rw [h1eq]
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact (D.htri b2 e2 he2).2.1 hu2
        · exact hb2
        · exact (D.htri b2 e2 he2).2.1 hv2_in
      have heq_tri : D.tri b1 e1 = D.tri b2 e2 :=
        eq_of_subset_of_card_le hsub (by rw [(D.htri b1 e1 he1).1, (D.htri b2 e2 he2).1])
      cases b1 <;> cases b2
      · exact h0ne heq_tri
      · have := (D.htri true e2 he2).2.2 e1 (D.hEcard e1 he1) (heq_tri ▸ (D.htri false e1 he1).2.1)
        exact D.hdiff e1 he1 (heq_tri.trans this.2.symm)
      · have := (D.htri false e2 he2).2.2 e1 (D.hEcard e1 he1) (heq_tri ▸ (D.htri true e1 he1).2.1)
        exact D.hdiff e1 he1 (this.2.trans heq_tri.symm)
      · exact h1ne heq_tri
    rcases mem_union.mp (mem_sdiff.mp hv2_O1).1 with h1a | h1b <;>
    rcases mem_union.mp (mem_sdiff.mp hv1_O2).1 with h2a | h2b
    · exact htri_eq_of false false h1a h2a
    · exact htri_eq_of false true h1a h2b
    · exact htri_eq_of true false h1b h2a
    · exact htri_eq_of true true h1b h2b

lemma TriDecomp.no_single_tri_conflict {k : Nat} (D : TriDecomp k)
    (b1 b2 : Bool) {e1 e2 : Finset (Fin k)} (he1 : e1 ∈ D.E) (he2 : e2 ∈ D.E) (hne : e1 ≠ e2)
    (hdiff : b1 = b2 → D.tri b1 e1 ≠ D.tri b2 e2) :
    ∃ j, j ∉ D.tri b1 e1 \ e1 ∧ j ∉ D.tri b2 e2 \ e2 ∧ (j ∈ e1 ↔ j ∉ e2) := by
  by_contra hall
  push Not at hall
  obtain ⟨t1, ht1⟩ := card_eq_one.mp (D.tri_sdiff_card b1 he1)
  obtain ⟨t2, ht2⟩ := card_eq_one.mp (D.tri_sdiff_card b2 he2)
  have h1sub : e1 \ e2 ⊆ {t2} := by
    intro j hj
    have hj1 := (mem_sdiff.mp hj).1
    have hj2 := (mem_sdiff.mp hj).2
    by_contra hnot
    have hnot1 : j ∉ D.tri b1 e1 \ e1 := fun h => (mem_sdiff.mp h).2 hj1
    have hnot2 : j ∉ D.tri b2 e2 \ e2 := by rw [ht2]; exact hnot
    have := hall j hnot1 hnot2; tauto
  have h2sub : e2 \ e1 ⊆ {t1} := by
    intro j hj
    have hj2 := (mem_sdiff.mp hj).1
    have hj1 := (mem_sdiff.mp hj).2
    by_contra hnot
    have hnot2 : j ∉ D.tri b2 e2 \ e2 := fun h => (mem_sdiff.mp h).2 hj2
    have hnot1 : j ∉ D.tri b1 e1 \ e1 := by rw [ht1]; exact hnot
    have := hall j hnot1 hnot2; tauto
  have hsub_tri : e1 ⊆ D.tri b2 e2 := by
    intro j hj1
    by_cases hj2 : j ∈ e2
    · exact (D.htri b2 e2 he2).2.1 hj2
    · have : j = t2 := mem_singleton.mp (h1sub (mem_sdiff.mpr ⟨hj1, hj2⟩))
      have ht2m : t2 ∈ D.tri b2 e2 \ e2 := by rw [ht2]; exact mem_singleton_self t2
      exact this ▸ (mem_sdiff.mp ht2m).1
  have ht1_sub : D.tri b1 e1 ⊆ D.tri b2 e2 := by
    intro j hj
    by_cases hj1 : j ∈ e1
    · exact hsub_tri hj1
    · have hjt1 : j = t1 := mem_singleton.mp (ht1 ▸ mem_sdiff.mpr ⟨hj, hj1⟩)
      have hsd2_ne : (e2 \ e1).Nonempty := by
        by_contra h0
        exact hne (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h0))
          (by rw [D.hEcard e1 he1, D.hEcard e2 he2])).symm
      obtain ⟨u, hu⟩ := hsd2_ne
      have hut1 : u = t1 := mem_singleton.mp (h2sub hu)
      exact hjt1 ▸ hut1 ▸ (D.htri b2 e2 he2).2.1 (mem_sdiff.mp hu).1
  have htri_eq : D.tri b1 e1 = D.tri b2 e2 :=
    eq_of_subset_of_card_le ht1_sub (by rw [(D.htri b1 e1 he1).1, (D.htri b2 e2 he2).1])
  have htr1 : D.tri b2 e1 = D.tri b2 e2 := ((D.htri b2 e2 he2).2.2 e1 (D.hEcard e1 he1) hsub_tri).2
  by_cases hbb : b1 = b2
  · exact hdiff hbb htri_eq
  · cases b1 <;> cases b2
    · exact hbb rfl
    · exact D.hdiff e1 he1 (htri_eq.trans htr1.symm)
    · exact D.hdiff e1 he1 (htr1.trans htri_eq.symm)
    · exact hbb rfl

lemma TriDecomp.exists_score_R {k : Nat} (D : TriDecomp k) (a b : Nat) :
    ∃ m : Finset (Fin k) → Finset (Fin k), D.fits m ∧ D.score a b m = a * (k + 2 * (D.E.card / 3)) := by
  let L := Fin k ⊕ ({τ // τ ∈ D.tris false} ⊕ {τ // τ ∈ D.tris true})
  let adj : L → Finset (Finset (Fin k)) := fun x =>
    match x with
    | Sum.inl v => D.E.filter (fun e => v ∈ e)
    | Sum.inr (Sum.inl τ) => D.E.filter (fun e => D.tri false e = τ.1)
    | Sum.inr (Sum.inr τ) => D.E.filter (fun e => D.tri true e = τ.1)
  have hHall : ∀ S : Finset L, S.card ≤ (S.biUnion adj).card := by
    intro S
    let N := S.biUnion adj
    let SV : Finset (Fin k) := Finset.univ.filter (fun v => Sum.inl v ∈ S)
    let S0 : Finset {τ // τ ∈ D.tris false} := Finset.univ.filter (fun τ => Sum.inr (Sum.inl τ) ∈ S)
    let S1 : Finset {τ // τ ∈ D.tris true} := Finset.univ.filter (fun τ => Sum.inr (Sum.inr τ) ∈ S)
    have hScard : S.card = SV.card + S0.card + S1.card := by
      have h1 : S = SV.image Sum.inl ∪ (S0.image (Sum.inr ∘ Sum.inl) ∪
          S1.image (Sum.inr ∘ Sum.inr)) := by
        ext x
        rcases x with v | (τ | τ)
        · simp [SV, S0, S1]
          exact ⟨fun h => ⟨v, h, rfl⟩, fun ⟨a, ha, h⟩ => h ▸ ha⟩
        · simp only [SV, S0, S1, mem_union, mem_image, mem_filter, mem_univ, true_and,
            Function.comp_apply, reduceCtorEq, and_false, exists_false, false_or]
          constructor
          · intro h; exact Or.inl ⟨τ, h, rfl⟩
          · rintro (⟨a, ha, h⟩ | ⟨_, _, h⟩)
            · cases h; exact ha
            · cases h
        · simp only [SV, S0, S1, mem_union, mem_image, mem_filter, mem_univ, true_and,
            Function.comp_apply, reduceCtorEq, and_false, exists_false, false_or]
          constructor
          · intro h; exact Or.inr ⟨τ, h, rfl⟩
          · rintro (⟨_, _, h⟩ | ⟨a, ha, h⟩)
            · cases h
            · cases h; exact ha
      rw [h1, card_union_of_disjoint, card_union_of_disjoint,
          card_image_of_injective _ Sum.inl_injective,
          card_image_of_injective _ (Sum.inr_injective.comp Sum.inl_injective),
          card_image_of_injective _ (Sum.inr_injective.comp Sum.inr_injective)]
      · omega
      · rw [disjoint_left]; intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := mem_image.mp hx1; obtain ⟨_, _, h⟩ := mem_image.mp hx2; cases h
      · rw [disjoint_left]; intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := mem_image.mp hx1
        rcases mem_union.mp hx2 with h | h <;> (obtain ⟨_, _, h'⟩ := mem_image.mp h; cases h')
    have hNsub : N ⊆ D.E := by
      intro e he
      obtain ⟨x, _, hxe⟩ := mem_biUnion.mp he
      rcases x with v | (τ | τ) <;> exact (mem_filter.mp hxe).1
    have hV_sum : 6 * SV.card ≤ N.sum (fun e => (e ∩ SV).card) := by
      have h1 : 6 * SV.card ≤ SV.sum (fun v => (D.E.filter (fun e => v ∈ e)).card) := by
        calc 6 * SV.card = SV.sum (fun _ => 6) := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ SV.sum (fun v => (D.E.filter (fun e => v ∈ e)).card) := sum_le_sum (fun v _ => D.hdeg v)
      have h2 : SV.sum (fun v => (D.E.filter (fun e => v ∈ e)).card) =
          N.sum (fun e => (e ∩ SV).card) := by
        have hsub : ∀ v ∈ SV, D.E.filter (fun e => v ∈ e) = N.filter (fun e => v ∈ e) := by
          intro v hv
          ext e
          simp only [mem_filter]
          constructor
          · intro he; exact ⟨mem_biUnion.mpr ⟨Sum.inl v, (mem_filter.mp hv).2, mem_filter.mpr he⟩, he.2⟩
          · intro he; exact ⟨hNsub he.1, he.2⟩
        calc SV.sum (fun v => (D.E.filter (fun e => v ∈ e)).card)
            = SV.sum (fun v => (N.filter (fun e => v ∈ e)).card) :=
                sum_congr rfl (fun v hv => congrArg Finset.card (hsub v hv))
          _ = SV.sum (fun v => N.sum (fun e => if v ∈ e then 1 else 0)) := by simp only [card_filter]
          _ = N.sum (fun e => SV.sum (fun v => if v ∈ e then 1 else 0)) := sum_comm
          _ = N.sum (fun e => (e ∩ SV).card) := by
                refine sum_congr rfl (fun e _ => ?_)
                rw [← card_filter]
                congr 1; ext v; simp [and_comm]
      omega
    have h0_sum : 3 * S0.card = N.sum (fun e => if ∃ τ ∈ S0, D.tri false e = τ.1 then 1 else 0) := by
      have h1 : 3 * S0.card = S0.sum (fun τ => (D.E.filter (fun e => D.tri false e = τ.1)).card) := by
        calc 3 * S0.card = S0.sum (fun _ => 3) := by rw [sum_const, smul_eq_mul, mul_comm]
          _ = S0.sum (fun τ => (D.E.filter (fun e => D.tri false e = τ.1)).card) :=
                sum_congr rfl (fun τ _ => (D.tri_fiber_card false τ.2).symm)
      rw [h1]
      have hsub : ∀ τ ∈ S0, D.E.filter (fun e => D.tri false e = τ.1) = N.filter (fun e => D.tri false e = τ.1) := by
        intro τ hτ
        ext e; simp only [mem_filter]
        constructor
        · intro he; exact ⟨mem_biUnion.mpr ⟨Sum.inr (Sum.inl τ), (mem_filter.mp hτ).2, mem_filter.mpr he⟩, he.2⟩
        · intro he; exact ⟨hNsub he.1, he.2⟩
      calc S0.sum (fun τ => (D.E.filter (fun e => D.tri false e = τ.1)).card)
          = S0.sum (fun τ => (N.filter (fun e => D.tri false e = τ.1)).card) :=
              sum_congr rfl (fun τ hτ => congrArg Finset.card (hsub τ hτ))
        _ = S0.sum (fun τ => N.sum (fun e => if D.tri false e = τ.1 then 1 else 0)) := by simp only [card_filter]
        _ = N.sum (fun e => S0.sum (fun τ => if D.tri false e = τ.1 then 1 else 0)) := sum_comm
        _ = N.sum (fun e => if ∃ τ ∈ S0, D.tri false e = τ.1 then 1 else 0) := by
              refine sum_congr rfl (fun e _ => ?_)
              split_ifs with hex
              · obtain ⟨τ0, hτ0, hτ0eq⟩ := hex
                rw [sum_eq_single τ0]
                · simp [hτ0eq]
                · intro τ _ hne
                  have hne' : D.tri false e ≠ τ.1 := fun h => hne (Subtype.ext (hτ0eq.symm.trans h)).symm
                  simp [hne']
                · intro hnot; exact absurd hτ0 hnot
              · apply sum_eq_zero
                intro τ hτ
                have hne' : D.tri false e ≠ τ.1 := fun h => hex ⟨τ, hτ, h⟩
                simp [hne']
    have h1_sum : 3 * S1.card = N.sum (fun e => if ∃ τ ∈ S1, D.tri true e = τ.1 then 1 else 0) := by
      have h1 : 3 * S1.card = S1.sum (fun τ => (D.E.filter (fun e => D.tri true e = τ.1)).card) := by
        calc 3 * S1.card = S1.sum (fun _ => 3) := by rw [sum_const, smul_eq_mul, mul_comm]
          _ = S1.sum (fun τ => (D.E.filter (fun e => D.tri true e = τ.1)).card) :=
                sum_congr rfl (fun τ _ => (D.tri_fiber_card true τ.2).symm)
      rw [h1]
      have hsub : ∀ τ ∈ S1, D.E.filter (fun e => D.tri true e = τ.1) = N.filter (fun e => D.tri true e = τ.1) := by
        intro τ hτ
        ext e; simp only [mem_filter]
        constructor
        · intro he; exact ⟨mem_biUnion.mpr ⟨Sum.inr (Sum.inr τ), (mem_filter.mp hτ).2, mem_filter.mpr he⟩, he.2⟩
        · intro he; exact ⟨hNsub he.1, he.2⟩
      calc S1.sum (fun τ => (D.E.filter (fun e => D.tri true e = τ.1)).card)
          = S1.sum (fun τ => (N.filter (fun e => D.tri true e = τ.1)).card) :=
              sum_congr rfl (fun τ hτ => congrArg Finset.card (hsub τ hτ))
        _ = S1.sum (fun τ => N.sum (fun e => if D.tri true e = τ.1 then 1 else 0)) := by simp only [card_filter]
        _ = N.sum (fun e => S1.sum (fun τ => if D.tri true e = τ.1 then 1 else 0)) := sum_comm
        _ = N.sum (fun e => if ∃ τ ∈ S1, D.tri true e = τ.1 then 1 else 0) := by
              refine sum_congr rfl (fun e _ => ?_)
              split_ifs with hex
              · obtain ⟨τ0, hτ0, hτ0eq⟩ := hex
                rw [sum_eq_single τ0]
                · simp [hτ0eq]
                · intro τ _ hne
                  have hne' : D.tri true e ≠ τ.1 := fun h => hne (Subtype.ext (hτ0eq.symm.trans h)).symm
                  simp [hne']
                · intro hnot; exact absurd hτ0 hnot
              · apply sum_eq_zero
                intro τ hτ
                have hne' : D.tri true e ≠ τ.1 := fun h => hex ⟨τ, hτ, h⟩
                simp [hne']
    have h6N : N.sum (fun e => (e ∩ SV).card +
        2 * (if ∃ τ ∈ S0, D.tri false e = τ.1 then 1 else 0) +
        2 * (if ∃ τ ∈ S1, D.tri true e = τ.1 then 1 else 0)) ≤ 6 * N.card := by
      calc _ ≤ N.sum (fun _ => 6) := by
            apply sum_le_sum
            intro e he
            have hec : (e ∩ SV).card ≤ 2 := (card_le_card inter_subset_left).trans (by rw [D.hEcard e (hNsub he)])
            split_ifs <;> omega
        _ = 6 * N.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hsplit_sum : N.sum (fun e => (e ∩ SV).card +
        2 * (if ∃ τ ∈ S0, D.tri false e = τ.1 then 1 else 0) +
        2 * (if ∃ τ ∈ S1, D.tri true e = τ.1 then 1 else 0)) =
        N.sum (fun e => (e ∩ SV).card) +
        2 * N.sum (fun e => if ∃ τ ∈ S0, D.tri false e = τ.1 then 1 else 0) +
        2 * N.sum (fun e => if ∃ τ ∈ S1, D.tri true e = τ.1 then 1 else 0) := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    change S.card ≤ N.card
    omega
  obtain ⟨f, hfinj, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective adj).mp hHall
  classical
  let O : Finset (Fin k) → Finset (Fin k) := fun e =>
    if h : ∃ x : L, f x = e then
      match Classical.choose h with
      | Sum.inl v => e.erase v
      | Sum.inr (Sum.inl _) => D.tri false e \ e
      | Sum.inr (Sum.inr _) => D.tri true e \ e
    else ∅
  have hOf : ∀ x : L, O (f x) =
      match x with
      | Sum.inl v => (f (Sum.inl v)).erase v
      | Sum.inr (Sum.inl _) => D.tri false (f x) \ f x
      | Sum.inr (Sum.inr _) => D.tri true (f x) \ f x := by
    intro x
    dsimp only [O]
    have hex : ∃ y : L, f y = f x := ⟨x, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hch : Classical.choose hex = x := hfinj (Classical.choose_spec hex)
    rw [hch]
    rcases x with v | (τ | τ) <;> rfl
  have hfE : ∀ x : L, f x ∈ D.E := by
    intro x
    have hm := hfmem x
    rcases x with v | (τ | τ) <;> exact (mem_filter.mp hm).1
  have hOcard1 : ∀ x : L, (O (f x)).card = 1 := by
    intro x
    rw [hOf x]
    rcases x with v | (τ | τ)
    · have hv : v ∈ f (Sum.inl v) := (mem_filter.mp (hfmem (Sum.inl v))).2
      rw [card_erase_of_mem hv, D.hEcard _ (hfE _)]
    · exact D.tri_sdiff_card false (hfE _)
    · exact D.tri_sdiff_card true (hfE _)
  have hfits : D.fits (fun x => Finset.univ \ O x) := by
    apply D.fits_of_omit O
    · intro x hxE
      dsimp only [O]
      have hnot : ¬ ∃ y : L, f y = x := fun ⟨y, hy⟩ => hxE (hy ▸ hfE y)
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
    · intro e he
      dsimp only [O]
      split_ifs with h
      · cases hch : Classical.choose h with
        | inl v => exact Or.inl (erase_subset v e)
        | inr s =>
          cases s with
          | inl τ => exact Or.inr (sdiff_subset_sdiff subset_union_left subset_rfl)
          | inr τ => exact Or.inr (sdiff_subset_sdiff subset_union_right subset_rfl)
      · exact Or.inl (empty_subset e)
    · intro e1 he1 e2 he2 hne
      by_cases h1 : ∃ x1 : L, f x1 = e1
      · by_cases h2 : ∃ x2 : L, f x2 = e2
        · obtain ⟨x1, rfl⟩ := h1
          obtain ⟨x2, rfl⟩ := h2
          have hxne : x1 ≠ x2 := fun h => hne (congrArg f h)
          have hsym_card : 2 ≤ (f x1 \ f x2 ∪ f x2 \ f x1).card := by
            have hdisj : Disjoint (f x1 \ f x2) (f x2 \ f x1) :=
              disjoint_sdiff_sdiff
            rw [card_union_of_disjoint hdisj]
            have h1pos : 0 < (f x1 \ f x2).card := by
              by_contra h0
              have hs : f x1 ⊆ f x2 := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
              exact hne (eq_of_subset_of_card_le hs (by rw [D.hEcard _ he1, D.hEcard _ he2]))
            have h2pos : 0 < (f x2 \ f x1).card := by
              by_contra h0
              have hs : f x2 ⊆ f x1 := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
              exact hne (eq_of_subset_of_card_le hs (by rw [D.hEcard _ he1, D.hEcard _ he2])).symm
            omega
          rcases x1 with v1 | (τ1 | τ1) <;> rcases x2 with v2 | (τ2 | τ2)
          · -- Both vertex-omitting: v1 ≠ v2
            have hvne : v1 ≠ v2 := fun h => hxne (congrArg Sum.inl h)
            have hv1m : v1 ∈ f (Sum.inl v1) := (mem_filter.mp (hfmem (Sum.inl v1))).2
            have hv2m : v2 ∈ f (Sum.inl v2) := (mem_filter.mp (hfmem (Sum.inl v2))).2
            by_cases hv1_in2 : v1 ∈ f (Sum.inl v2)
            · by_cases hv2_in1 : v2 ∈ f (Sum.inl v1)
              · exfalso
                apply hne
                have hs : ({v1, v2} : Finset (Fin k)) ⊆ f (Sum.inl v1) := by
                  intro u hu; simp only [mem_insert, mem_singleton] at hu
                  rcases hu with rfl | rfl; exact hv1m; exact hv2_in1
                have hs2 : ({v1, v2} : Finset (Fin k)) ⊆ f (Sum.inl v2) := by
                  intro u hu; simp only [mem_insert, mem_singleton] at hu
                  rcases hu with rfl | rfl; exact hv1_in2; exact hv2m
                have heq1 := eq_of_subset_of_card_le hs (by rw [card_pair hvne, D.hEcard _ he1])
                have heq2 := eq_of_subset_of_card_le hs2 (by rw [card_pair hvne, D.hEcard _ he2])
                exact heq1.symm.trans heq2
              · refine ⟨v2, ?_, ?_, by simp [hv2_in1, hv2m]⟩
                · rw [hOf (Sum.inl v1)]; intro h; exact hv2_in1 (mem_of_mem_erase h)
                · rw [hOf (Sum.inl v2)]; exact notMem_erase v2 _
            · refine ⟨v1, ?_, ?_, by simp [hv1m, hv1_in2]⟩
              · rw [hOf (Sum.inl v1)]; exact notMem_erase v1 _
              · rw [hOf (Sum.inl v2)]; intro h; exact hv1_in2 (mem_of_mem_erase h)
          · -- Vertex vs false-triangle: any j ∈ e2 \ e1 is not in O e2 (disjoint from e2)
            have hne_sd : (f (Sum.inr (Sum.inl τ2)) \ f (Sum.inl v1)).Nonempty := by
              by_contra h0
              have hs : f (Sum.inr (Sum.inl τ2)) ⊆ f (Sum.inl v1) :=
                sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h0)
              exact hne (eq_of_subset_of_card_le hs (by rw [D.hEcard _ he1, D.hEcard _ he2])).symm
            obtain ⟨j, hj⟩ := hne_sd
            have hj2 := (mem_sdiff.mp hj).1
            have hj1 := (mem_sdiff.mp hj).2
            refine ⟨j, ?_, ?_, by simp [hj1, hj2]⟩
            · rw [hOf (Sum.inl v1)]; intro h; exact hj1 (mem_of_mem_erase h)
            · rw [hOf (Sum.inr (Sum.inl τ2))]; intro h; exact (mem_sdiff.mp h).2 hj2
          · -- Vertex vs true-triangle
            have hne_sd : (f (Sum.inr (Sum.inr τ2)) \ f (Sum.inl v1)).Nonempty := by
              by_contra h0
              have hs : f (Sum.inr (Sum.inr τ2)) ⊆ f (Sum.inl v1) :=
                sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h0)
              exact hne (eq_of_subset_of_card_le hs (by rw [D.hEcard _ he1, D.hEcard _ he2])).symm
            obtain ⟨j, hj⟩ := hne_sd
            have hj2 := (mem_sdiff.mp hj).1
            have hj1 := (mem_sdiff.mp hj).2
            refine ⟨j, ?_, ?_, by simp [hj1, hj2]⟩
            · rw [hOf (Sum.inl v1)]; intro h; exact hj1 (mem_of_mem_erase h)
            · rw [hOf (Sum.inr (Sum.inr τ2))]; intro h; exact (mem_sdiff.mp h).2 hj2
          · -- false-triangle vs Vertex
            have hne_sd : (f (Sum.inr (Sum.inl τ1)) \ f (Sum.inl v2)).Nonempty := by
              by_contra h0
              have hs : f (Sum.inr (Sum.inl τ1)) ⊆ f (Sum.inl v2) :=
                sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h0)
              exact hne (eq_of_subset_of_card_le hs (by rw [D.hEcard _ he1, D.hEcard _ he2]))
            obtain ⟨j, hj⟩ := hne_sd
            have hj1 := (mem_sdiff.mp hj).1
            have hj2 := (mem_sdiff.mp hj).2
            refine ⟨j, ?_, ?_, by simp [hj1, hj2]⟩
            · rw [hOf (Sum.inr (Sum.inl τ1))]; intro h; exact (mem_sdiff.mp h).2 hj1
            · rw [hOf (Sum.inl v2)]; intro h; exact hj2 (mem_of_mem_erase h)
          · rw [hOf (Sum.inr (Sum.inl τ1)), hOf (Sum.inr (Sum.inl τ2))]
            apply D.no_single_tri_conflict false false he1 he2 hne
            intro _
            have hτne : τ1 ≠ τ2 := fun h => hxne (congrArg (fun τ => Sum.inr (Sum.inl τ)) h)
            rw [(mem_filter.mp (hfmem (Sum.inr (Sum.inl τ1)))).2,
                (mem_filter.mp (hfmem (Sum.inr (Sum.inl τ2)))).2]
            exact fun h => hτne (Subtype.ext h)
          · rw [hOf (Sum.inr (Sum.inl τ1)), hOf (Sum.inr (Sum.inr τ2))]
            exact D.no_single_tri_conflict false true he1 he2 hne (fun h => by cases h)
          · have hne_sd : (f (Sum.inr (Sum.inr τ1)) \ f (Sum.inl v2)).Nonempty := by
              by_contra h0
              have hs := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h0)
              exact hne (eq_of_subset_of_card_le hs (by rw [D.hEcard _ he1, D.hEcard _ he2]))
            obtain ⟨j, hj⟩ := hne_sd
            have hj1 := (mem_sdiff.mp hj).1
            have hj2 := (mem_sdiff.mp hj).2
            refine ⟨j, ?_, ?_, by simp [hj1, hj2]⟩
            · rw [hOf (Sum.inr (Sum.inr τ1))]; intro h; exact (mem_sdiff.mp h).2 hj1
            · rw [hOf (Sum.inl v2)]; intro h; exact hj2 (mem_of_mem_erase h)
          · rw [hOf (Sum.inr (Sum.inr τ1)), hOf (Sum.inr (Sum.inl τ2))]
            exact D.no_single_tri_conflict true false he1 he2 hne (fun h => by cases h)
          · rw [hOf (Sum.inr (Sum.inr τ1)), hOf (Sum.inr (Sum.inr τ2))]
            apply D.no_single_tri_conflict true true he1 he2 hne
            intro _
            have hτne : τ1 ≠ τ2 := fun h => hxne (congrArg (fun τ => Sum.inr (Sum.inr τ)) h)
            rw [(mem_filter.mp (hfmem (Sum.inr (Sum.inr τ1)))).2,
                (mem_filter.mp (hfmem (Sum.inr (Sum.inr τ2)))).2]
            exact fun h => hτne (Subtype.ext h)
        · -- e2 not in image of f, so O e2 = ∅ and |O e1| = 1 < 2 ≤ |e1 Δ e2|
          obtain ⟨x1, rfl⟩ := h1
          have hO2 : O e2 = ∅ := by
            dsimp only [O]; rw [dite_eq_right_of_eq_false (eq_false h2)]
          have hne_sym : ∃ j, j ∉ O (f x1) ∧ (j ∈ f x1 ↔ j ∉ e2) := by
            have hcard_sym : 2 ≤ (f x1 \ e2 ∪ e2 \ f x1).card := by
              rw [card_union_of_disjoint disjoint_sdiff_sdiff]
              have h1pos : 0 < (f x1 \ e2).card := by
                by_contra h0
                exact hne (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
                  (by rw [D.hEcard _ he1, D.hEcard _ he2]))
              have h2pos : 0 < (e2 \ f x1).card := by
                by_contra h0
                exact hne (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
                  (by rw [D.hEcard _ he1, D.hEcard _ he2])).symm
              omega
            have hnot_sub : ¬ (f x1 \ e2 ∪ e2 \ f x1) ⊆ O (f x1) := fun hsub => by
              have := card_le_card hsub; rw [hOcard1 x1] at this; omega
            rw [not_subset] at hnot_sub
            obtain ⟨j, hjU, hjO⟩ := hnot_sub
            refine ⟨j, hjO, ?_⟩
            rcases mem_union.mp hjU with h | h
            · simp [(mem_sdiff.mp h).1, (mem_sdiff.mp h).2]
            · simp [(mem_sdiff.mp h).1, (mem_sdiff.mp h).2]
          obtain ⟨j, hjO, hsym⟩ := hne_sym
          exact ⟨j, hjO, hO2 ▸ notMem_empty j, hsym⟩
      · -- e1 not in image of f, so O e1 = ∅
        have hO1 : O e1 = ∅ := by
          dsimp only [O]; rw [dite_eq_right_of_eq_false (eq_false h1)]
        have hO2_le1 : (O e2).card ≤ 1 := by
          by_cases h2 : ∃ x2 : L, f x2 = e2
          · obtain ⟨x2, rfl⟩ := h2; rw [hOcard1 x2]
          · have : O e2 = ∅ := by dsimp only [O]; rw [dite_eq_right_of_eq_false (eq_false h2)]
            rw [this, card_empty]; omega
        have hcard_sym : 2 ≤ (e1 \ e2 ∪ e2 \ e1).card := by
          rw [card_union_of_disjoint disjoint_sdiff_sdiff]
          have h1pos : 0 < (e1 \ e2).card := by
            by_contra h0
            exact hne (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
              (by rw [D.hEcard _ he1, D.hEcard _ he2]))
          have h2pos : 0 < (e2 \ e1).card := by
            by_contra h0
            exact hne (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
              (by rw [D.hEcard _ he1, D.hEcard _ he2])).symm
          omega
        have hnot_sub : ¬ (e1 \ e2 ∪ e2 \ e1) ⊆ O e2 := fun hsub => by
          have := card_le_card hsub; omega
        rw [not_subset] at hnot_sub
        obtain ⟨j, hjU, hjO⟩ := hnot_sub
        refine ⟨j, hO1 ▸ notMem_empty j, hjO, ?_⟩
        rcases mem_union.mp hjU with h | h
        · simp [(mem_sdiff.mp h).1, (mem_sdiff.mp h).2]
        · simp [(mem_sdiff.mp h).1, (mem_sdiff.mp h).2]
  refine ⟨fun x => Finset.univ \ O x, hfits, ?_⟩
  unfold TriDecomp.score
  have hN1 : (D.E.filter (fun e => (Finset.univ \ O e).card < k)).card = k + 2 * (D.E.card / 3) := by
    have hEq : D.E.filter (fun e => (Finset.univ \ O e).card < k) = Finset.univ.image f := by
      ext e
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨heE, hlt⟩
        by_contra hnot
        have hO0 : O e = ∅ := by dsimp only [O]; rw [dite_eq_right_of_eq_false (eq_false hnot)]
        rw [hO0, sdiff_empty, card_univ, Fintype.card_fin] at hlt; omega
      · rintro ⟨x, rfl⟩
        refine ⟨hfE x, ?_⟩
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hOcard1 x]
        have hkpos : 0 < k := by
          have := D.hEcard _ (hfE x)
          have hle : (f x).card ≤ k := by simpa using card_le_univ (f x)
          omega
        omega
    rw [hEq, card_image_of_injective _ hfinj, card_univ]
    simp only [L, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe,
      D.tris_card_eq_div false, D.tris_card_eq_div true]
    omega
  have hN2 : (D.E.filter (fun e => (Finset.univ \ O e).card + 2 ≤ k)).card = 0 := by
    rw [card_eq_zero]
    ext e
    simp only [mem_filter, notMem_empty, iff_false, not_and, not_le]
    intro _
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have hOle1 : (O e).card ≤ 1 := by
      by_cases h : ∃ x : L, f x = e
      · obtain ⟨x, rfl⟩ := h; rw [hOcard1 x]
      · have : O e = ∅ := by dsimp only [O]; rw [dite_eq_right_of_eq_false (eq_false h)]
        rw [this, card_empty]; omega
    omega
  rw [hN1, hN2, mul_zero, add_zero]

lemma TriDecomp.exists_score_T1 {k : Nat} (D : TriDecomp k) (a b : Nat) :
    let T := D.E.card / 3
    let R := k + 2 * T
    ∃ m : Finset (Fin k) → Finset (Fin k), D.fits m ∧
      D.score a b m = a * (R - (T + 1)) + b * (T + 1) := by
  intro T R
  let T0 := {τ // τ ∈ D.tris false}
  let T1 := {τ // τ ∈ D.tris true}
  let adjT : T0 → Finset T1 := fun τ0 =>
    Finset.univ.filter (fun τ1 : T1 => ∃ e ∈ D.E, D.tri false e = τ0.1 ∧ D.tri true e = τ1.1)
  have hHallT : ∀ S : Finset T0, S.card ≤ (S.biUnion adjT).card := by
    intro S
    let N := S.biUnion adjT
    let ES := D.E.filter (fun e => ∃ τ0 ∈ S, D.tri false e = τ0.1)
    let EN := D.E.filter (fun e => ∃ τ1 ∈ N, D.tri true e = τ1.1)
    have hES_card : ES.card = 3 * S.card := by
      have hEq : ES = S.biUnion (fun τ0 => D.E.filter (fun e => D.tri false e = τ0.1)) := by
        ext e; simp only [ES, mem_filter, mem_biUnion]; tauto
      rw [hEq, card_biUnion]
      · calc S.sum (fun τ0 => (D.E.filter (fun e => D.tri false e = τ0.1)).card)
            = S.sum (fun _ => 3) := sum_congr rfl (fun τ0 _ => D.tri_fiber_card false τ0.2)
          _ = 3 * S.card := by rw [sum_const, smul_eq_mul, mul_comm]
      · intro τa _ τb _ hne; dsimp only [Function.onFun]; rw [disjoint_left]
        intro e h1 h2; exact hne (Subtype.ext ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
    have hEN_card : EN.card = 3 * N.card := by
      have hEq : EN = N.biUnion (fun τ1 => D.E.filter (fun e => D.tri true e = τ1.1)) := by
        ext e; simp only [EN, mem_filter, mem_biUnion]; tauto
      rw [hEq, card_biUnion]
      · calc N.sum (fun τ1 => (D.E.filter (fun e => D.tri true e = τ1.1)).card)
            = N.sum (fun _ => 3) := sum_congr rfl (fun τ1 _ => D.tri_fiber_card true τ1.2)
          _ = 3 * N.card := by rw [sum_const, smul_eq_mul, mul_comm]
      · intro τa _ τb _ hne; dsimp only [Function.onFun]; rw [disjoint_left]
        intro e h1 h2; exact hne (Subtype.ext ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
    have hsub : ES ⊆ EN := by
      intro e he
      obtain ⟨heE, τ0, hτ0S, hτ0eq⟩ := mem_filter.mp he
      let τ1 : T1 := ⟨D.tri true e, mem_image.mpr ⟨e, heE, rfl⟩⟩
      have hτ1N : τ1 ∈ N := mem_biUnion.mpr ⟨τ0, hτ0S, mem_filter.mpr ⟨mem_univ _, e, heE, hτ0eq, rfl⟩⟩
      exact mem_filter.mpr ⟨heE, τ1, hτ1N, rfl⟩
    have := card_le_card hsub
    change S.card ≤ N.card
    omega
  obtain ⟨gT, hgT_inj, hgT_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective adjT).mp hHallT
  classical
  let eMatch : T0 → Finset (Fin k) := fun τ0 =>
    Classical.choose (mem_filter.mp (hgT_mem τ0)).2
  have heMatch_spec : ∀ τ0 : T0, eMatch τ0 ∈ D.E ∧
      D.tri false (eMatch τ0) = τ0.1 ∧ D.tri true (eMatch τ0) = (gT τ0).1 := fun τ0 =>
    Classical.choose_spec (mem_filter.mp (hgT_mem τ0)).2
  have heMatch_inj : Function.Injective eMatch := by
    intro τa τb heq
    have h1 := (heMatch_spec τa).2.1
    have h2 := (heMatch_spec τb).2.1
    rw [heq] at h1
    exact Subtype.ext (h1.symm.trans h2)
  let M0 : Finset (Finset (Fin k)) := Finset.univ.image eMatch
  have hM0_sub : M0 ⊆ D.E := by
    intro e he; obtain ⟨τ0, _, rfl⟩ := mem_image.mp he; exact (heMatch_spec τ0).1
  have hM0_card : M0.card = T := by
    rw [card_image_of_injective _ heMatch_inj, card_univ, Fintype.card_coe, D.tris_card_eq_div false]
  have hM0_tri_inj : ∀ e1 ∈ M0, ∀ e2 ∈ M0, e1 ≠ e2 →
      D.tri false e1 ≠ D.tri false e2 ∧ D.tri true e1 ≠ D.tri true e2 := by
    intro e1 h1 e2 h2 hne
    obtain ⟨τ1, _, rfl⟩ := mem_image.mp h1
    obtain ⟨τ2, _, rfl⟩ := mem_image.mp h2
    have hτne : τ1 ≠ τ2 := fun h => hne (congrArg eMatch h)
    refine ⟨?_, ?_⟩
    · rw [(heMatch_spec τ1).2.1, (heMatch_spec τ2).2.1]
      exact fun h => hτne (Subtype.ext h)
    · rw [(heMatch_spec τ1).2.2, (heMatch_spec τ2).2.2]
      exact fun h => hτne (hgT_inj (Subtype.ext h))
  let G' := D.E \ M0
  have hG'_deg : ∀ v : Fin k, 3 ≤ (G'.filter (fun e => v ∈ e)).card := by
    intro v
    have hM0_inc : 2 * (M0.filter (fun e => v ∈ e)).card ≤ (D.E.filter (fun e => v ∈ e)).card := by
      let S := M0.filter (fun e => v ∈ e)
      have hfiber : ∀ e ∈ S, (D.E.filter (fun f => v ∈ f ∧ D.tri false f = D.tri false e)).card = 2 := by
        intro e he
        have heE := hM0_sub (mem_filter.mp he).1
        have hve := (mem_filter.mp he).2
        have htri := D.htri false e heE
        have hve_tri : v ∈ D.tri false e := htri.2.1 hve
        have hEq : D.E.filter (fun f => v ∈ f ∧ D.tri false f = D.tri false e) =
            ((D.tri false e).erase v).image (fun w => {v, w}) := by
          ext f
          simp only [mem_filter, mem_image, mem_erase]
          constructor
          · rintro ⟨hfE, hvf, hftri⟩
            have hfer : (f.erase v).card = 1 := by rw [card_erase_of_mem hvf, D.hEcard f hfE]
            obtain ⟨w, hw⟩ := card_eq_one.mp hfer
            have hwf : w ∈ f := mem_of_mem_erase (hw ▸ mem_singleton_self w)
            have hwne : w ≠ v := ne_of_mem_erase (hw ▸ mem_singleton_self w)
            have hwtri : w ∈ D.tri false e := hftri ▸ (D.htri false f hfE).2.1 hwf
            refine ⟨w, ⟨hwne, hwtri⟩, ?_⟩
            have := insert_erase hvf; rw [hw] at this; exact this
          · rintro ⟨w, ⟨hwne, hwtri⟩, rfl⟩
            have hcard2 : ({v, w} : Finset (Fin k)).card = 2 := card_pair hwne.symm
            have hsub : ({v, w} : Finset (Fin k)) ⊆ D.tri false e := by
              intro u hu; simp only [mem_insert, mem_singleton] at hu
              rcases hu with rfl | rfl; exact hve_tri; exact hwtri
            obtain ⟨h1, h2⟩ := htri.2.2 _ hcard2 hsub
            exact ⟨h1, mem_insert_self v _, h2⟩
        rw [hEq, card_image_of_injOn]
        · rw [card_erase_of_mem hve_tri, htri.1]
        · intro w1 hw1 w2 hw2 hpair
          dsimp only at hpair
          have h1ne : w1 ≠ v := (mem_erase.mp hw1).1
          have hm : w1 ∈ ({v, w2} : Finset (Fin k)) := by rw [← hpair]; exact mem_insert_of_mem (mem_singleton_self _)
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with h | h
          · exact absurd h h1ne
          · exact h
      have hbi_sub : S.biUnion (fun e => D.E.filter (fun f => v ∈ f ∧ D.tri false f = D.tri false e)) ⊆
          D.E.filter (fun f => v ∈ f) := by
        intro f hf
        obtain ⟨e, _, hf'⟩ := mem_biUnion.mp hf
        exact mem_filter.mpr ⟨(mem_filter.mp hf').1, (mem_filter.mp hf').2.1⟩
      have hc := card_le_card hbi_sub
      rw [card_biUnion] at hc
      · rw [sum_congr rfl hfiber, sum_const, smul_eq_mul, mul_comm] at hc
        exact hc
      · intro e1 he1 e2 he2 hne
        dsimp only [Function.onFun]; rw [disjoint_left]
        intro f h1 h2
        have htri_eq : D.tri false e1 = D.tri false e2 :=
          (mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2
        exact (hM0_tri_inj e1 (mem_filter.mp he1).1 e2 (mem_filter.mp he2).1 hne).1 htri_eq
    have hsplit : (D.E.filter (fun e => v ∈ e)).card =
        (G'.filter (fun e => v ∈ e)).card + (M0.filter (fun e => v ∈ e)).card := by
      have hdisj : Disjoint (G'.filter (fun e => v ∈ e)) (M0.filter (fun e => v ∈ e)) := by
        rw [disjoint_left]; intro e h1 h2
        exact (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
      have hu : G'.filter (fun e => v ∈ e) ∪ M0.filter (fun e => v ∈ e) = D.E.filter (fun e => v ∈ e) := by
        ext e; simp only [G', mem_union, mem_filter, mem_sdiff]
        constructor
        · rintro (⟨⟨heE, _⟩, hv⟩ | ⟨heM, hv⟩)
          · exact ⟨heE, hv⟩
          · exact ⟨hM0_sub heM, hv⟩
        · rintro ⟨heE, hv⟩
          by_cases hM : e ∈ M0
          · exact Or.inr ⟨hM, hv⟩
          · exact Or.inl ⟨⟨heE, hM⟩, hv⟩
      rw [← hu, card_union_of_disjoint hdisj]
    have hdv := D.hdeg v
    omega
  have hG'_ne : G'.Nonempty := by
    obtain ⟨e0, he0⟩ := D.hEne
    have h2 := D.hEcard e0 he0
    obtain ⟨v0, _⟩ := card_pos.mp (by omega : 0 < e0.card)
    have h3 := hG'_deg v0
    obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < (G'.filter (fun e => v0 ∈ e)).card)
    exact ⟨e, (mem_filter.mp he).1⟩
  obtain ⟨estar, hestar⟩ := hG'_ne
  have hestar_E : estar ∈ D.E := (mem_sdiff.mp hestar).1
  have hestar_notM0 : estar ∉ M0 := (mem_sdiff.mp hestar).2
  let G'' := G'.erase estar
  let Vrem := {v : Fin k // v ∉ estar}
  let adjV : Vrem → Finset (Finset (Fin k)) := fun v => G''.filter (fun e => v.1 ∈ e)
  have hHallV : ∀ S : Finset Vrem, S.card ≤ (S.biUnion adjV).card := by
    intro S
    let N := S.biUnion adjV
    have hN_sub : N ⊆ G'' := by
      intro e he; obtain ⟨v, _, hv⟩ := mem_biUnion.mp he; exact (mem_filter.mp hv).1
    have hdeg_rem : ∀ v : Vrem, 3 ≤ (adjV v).card := by
      intro v
      have hEq : adjV v = G'.filter (fun e => v.1 ∈ e) := by
        ext e
        simp only [adjV, G'', mem_filter, mem_erase]
        constructor
        · rintro ⟨⟨_, heG⟩, hv⟩; exact ⟨heG, hv⟩
        · rintro ⟨heG, hv⟩
          have hne : e ≠ estar := fun h => v.2 (h ▸ hv)
          exact ⟨⟨hne, heG⟩, hv⟩
      rw [hEq]; exact hG'_deg v.1
    have h3S : 3 * S.card ≤ N.sum (fun e => (S.filter (fun v => v.1 ∈ e)).card) := by
      calc 3 * S.card = S.sum (fun _ => 3) := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ S.sum (fun v => (adjV v).card) := sum_le_sum (fun v _ => hdeg_rem v)
        _ = S.sum (fun v => (N.filter (fun e => v.1 ∈ e)).card) := by
              refine sum_congr rfl (fun v hv => ?_)
              congr 1; ext e; simp only [mem_filter]
              constructor
              · intro h; exact ⟨mem_biUnion.mpr ⟨v, hv, h⟩, (mem_filter.mp h).2⟩
              · rintro ⟨heN, hve⟩; exact mem_filter.mpr ⟨hN_sub heN, hve⟩
        _ = S.sum (fun v => N.sum (fun e => if v.1 ∈ e then 1 else 0)) := by simp only [card_filter]
        _ = N.sum (fun e => S.sum (fun v => if v.1 ∈ e then 1 else 0)) := sum_comm
        _ = N.sum (fun e => (S.filter (fun v => v.1 ∈ e)).card) := by simp only [card_filter]
    have h2N : N.sum (fun e => (S.filter (fun v => v.1 ∈ e)).card) ≤ 2 * N.card := by
      calc _ ≤ N.sum (fun _ => 2) := by
            apply sum_le_sum
            intro e heN
            have heE : e ∈ D.E := (mem_sdiff.mp (mem_of_mem_erase (hN_sub heN))).1
            have hsub : (S.filter (fun v => v.1 ∈ e)).image Subtype.val ⊆ e := by
              intro u hu; obtain ⟨v, hv, rfl⟩ := mem_image.mp hu; exact (mem_filter.mp hv).2
            have hc := card_le_card hsub
            rw [card_image_of_injective _ Subtype.val_injective, D.hEcard e heE] at hc
            exact hc
        _ = 2 * N.card := by rw [sum_const, smul_eq_mul, mul_comm]
    change S.card ≤ N.card
    omega
  obtain ⟨fV, hfV_inj, hfV_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective adjV).mp hHallV
  let MV : Finset (Finset (Fin k)) := Finset.univ.image fV
  have hMV_sub_G'' : MV ⊆ G'' := by
    intro e he; obtain ⟨v, _, rfl⟩ := mem_image.mp he; exact (mem_filter.mp (hfV_mem v)).1
  have hMV_sub_E : MV ⊆ D.E := fun e he => (mem_sdiff.mp (mem_of_mem_erase (hMV_sub_G'' he))).1
  have hMV_disj_M0 : Disjoint MV M0 := by
    rw [disjoint_left]; intro e he1 he2
    exact (mem_sdiff.mp (mem_of_mem_erase (hMV_sub_G'' he1))).2 he2
  have hestar_notMV : estar ∉ MV := fun h => ne_of_mem_erase (hMV_sub_G'' h) rfl
  let O : Finset (Fin k) → Finset (Fin k) := fun e =>
    if e ∈ M0 then (D.tri false e ∪ D.tri true e) \ e
    else if e = estar then estar
    else if h : ∃ v : Vrem, fV v = e then e.erase (Classical.choose h).1
    else ∅
  have hO_M0 : ∀ e ∈ M0, O e = (D.tri false e ∪ D.tri true e) \ e := fun e he => by
    dsimp only [O]; rw [ite_eq_left_iff.mpr (fun h => absurd he h)]
  have hO_star : O estar = estar := by
    dsimp only [O]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hestar_notM0), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
  have hO_V : ∀ v : Vrem, O (fV v) = (fV v).erase v.1 := by
    intro v
    have hnotM0 : fV v ∉ M0 := disjoint_left.mp hMV_disj_M0 (mem_image.mpr ⟨v, mem_univ _, rfl⟩)
    have hnotstar : fV v ≠ estar := fun h => hestar_notMV (h ▸ mem_image.mpr ⟨v, mem_univ _, rfl⟩)
    have hex : ∃ u : Vrem, fV u = fV v := ⟨v, rfl⟩
    dsimp only [O]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnotM0),
        ite_eq_right_iff.mpr (fun h => absurd h hnotstar),
        dite_eq_left_of_eq_true (eq_true hex), hfV_inj (Classical.choose_spec hex)]
  have hO_other : ∀ e, e ∉ M0 → e ≠ estar → e ∉ MV → O e = ∅ := by
    intro e h1 h2 h3
    have hnot : ¬ ∃ v : Vrem, fV v = e := fun ⟨v, hv⟩ => h3 (mem_image.mpr ⟨v, mem_univ _, hv⟩)
    dsimp only [O]
    rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
        ite_eq_right_iff.mpr (fun h => absurd h h2),
        dite_eq_right_of_eq_false (eq_false hnot)]
  have hO_card_M0 : ∀ e ∈ M0, (O e).card = 2 := by
    intro e he
    rw [hO_M0 e he, card_sdiff_of_subset (subset_trans (D.htri false e (hM0_sub he)).2.1 subset_union_left),
        D.tri_union_card (hM0_sub he), D.hEcard e (hM0_sub he)]
  have hO_card_V : ∀ v : Vrem, (O (fV v)).card = 1 := by
    intro v
    rw [hO_V v, card_erase_of_mem (mem_filter.mp (hfV_mem v)).2,
        D.hEcard _ (hMV_sub_E (mem_image.mpr ⟨v, mem_univ _, rfl⟩))]
  have hfits : D.fits (fun x => Finset.univ \ O x) := by
    apply D.fits_of_omit O
    · intro x hxE
      exact hO_other x (fun h => hxE (hM0_sub h)) (fun h => hxE (h ▸ hestar_E))
        (fun h => hxE (hMV_sub_E h))
    · intro e he
      by_cases h1 : e ∈ M0
      · rw [hO_M0 e h1]; exact Or.inr subset_rfl
      · by_cases h2 : e = estar
        · rw [h2, hO_star]; exact Or.inl subset_rfl
        · by_cases h3 : e ∈ MV
          · obtain ⟨v, _, rfl⟩ := mem_image.mp h3
            rw [hO_V v]; exact Or.inl (erase_subset _ _)
          · rw [hO_other e h1 h2 h3]; exact Or.inl (empty_subset _)
    · intro e1 he1 e2 he2 hne
      have hsym_nonempty : ∀ a b : Finset (Fin k), a ∈ D.E → b ∈ D.E → a ≠ b → (a \ b).Nonempty := by
        intro a b ha hb hab
        by_contra h0
        exact hab (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h0))
          (by rw [D.hEcard a ha, D.hEcard b hb]))
      by_cases h1M : e1 ∈ M0
      · by_cases h2M : e2 ∈ M0
        · rw [hO_M0 e1 h1M, hO_M0 e2 h2M]
          obtain ⟨h0ne, h1ne⟩ := hM0_tri_inj e1 h1M e2 h2M hne
          exact D.no_cross_tri_conflict he1 he2 hne h0ne h1ne
        · -- e1 ∈ M0, e2 ∉ M0: O e2 ⊆ e2, so any j ∈ e1 \ e2 has j ∉ O e1 (disjoint from e1) and j ∉ O e2 (⊆ e2)!
          obtain ⟨j, hj⟩ := hsym_nonempty e1 e2 he1 he2 hne
          have hj1 := (mem_sdiff.mp hj).1
          have hj2 := (mem_sdiff.mp hj).2
          have hO2sub : O e2 ⊆ e2 := by
            by_cases h2s : e2 = estar
            · rw [h2s, hO_star]
            · by_cases h2V : e2 ∈ MV
              · obtain ⟨v, _, rfl⟩ := mem_image.mp h2V; rw [hO_V v]; exact erase_subset _ _
              · rw [hO_other e2 h2M h2s h2V]; exact empty_subset _
          refine ⟨j, ?_, fun h => hj2 (hO2sub h), by simp [hj1, hj2]⟩
          rw [hO_M0 e1 h1M]; exact fun h => (mem_sdiff.mp h).2 hj1
      · by_cases h2M : e2 ∈ M0
        · obtain ⟨j, hj⟩ := hsym_nonempty e2 e1 he2 he1 hne.symm
          have hj2 := (mem_sdiff.mp hj).1
          have hj1 := (mem_sdiff.mp hj).2
          have hO1sub : O e1 ⊆ e1 := by
            by_cases h1s : e1 = estar
            · rw [h1s, hO_star]
            · by_cases h1V : e1 ∈ MV
              · obtain ⟨v, _, rfl⟩ := mem_image.mp h1V; rw [hO_V v]; exact erase_subset _ _
              · rw [hO_other e1 h1M h1s h1V]; exact empty_subset _
          refine ⟨j, fun h => hj1 (hO1sub h), ?_, by simp [hj1, hj2]⟩
          rw [hO_M0 e2 h2M]; exact fun h => (mem_sdiff.mp h).2 hj2
        · -- Neither e1 nor e2 is in M0
          by_cases h1s : e1 = estar
          · subst e1
            have h2ns : e2 ≠ estar := hne.symm
            by_cases h2V : e2 ∈ MV
            · obtain ⟨v, _, rfl⟩ := mem_image.mp h2V
              refine ⟨v.1, ?_, ?_, by simp [v.2, (mem_filter.mp (hfV_mem v)).2]⟩
              · rw [hO_star]; exact v.2
              · rw [hO_V v]; exact notMem_erase _ _
            · obtain ⟨j, hj⟩ := hsym_nonempty e2 estar he2 he1 hne.symm
              rw [hO_star, hO_other e2 h2M h2ns h2V]
              exact ⟨j, (mem_sdiff.mp hj).2, notMem_empty j, by simp [(mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2]⟩
          · by_cases h2s : e2 = estar
            · subst e2
              by_cases h1V : e1 ∈ MV
              · obtain ⟨v, _, rfl⟩ := mem_image.mp h1V
                refine ⟨v.1, ?_, ?_, by simp [v.2, (mem_filter.mp (hfV_mem v)).2]⟩
                · rw [hO_V v]; exact notMem_erase _ _
                · rw [hO_star]; exact v.2
              · obtain ⟨j, hj⟩ := hsym_nonempty e1 estar he1 he2 hne
                rw [hO_star, hO_other e1 h1M h1s h1V]
                exact ⟨j, notMem_empty j, (mem_sdiff.mp hj).2, by simp [(mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2]⟩
            · -- Neither in M0 nor estar
              by_cases h1V : e1 ∈ MV
              · obtain ⟨v1, _, rfl⟩ := mem_image.mp h1V
                by_cases h2V : e2 ∈ MV
                · obtain ⟨v2, _, rfl⟩ := mem_image.mp h2V
                  have hvne : v1.1 ≠ v2.1 := fun h => hne (congrArg fV (Subtype.ext h))
                  have hv1m := (mem_filter.mp (hfV_mem v1)).2
                  have hv2m := (mem_filter.mp (hfV_mem v2)).2
                  by_cases hv1_in2 : v1.1 ∈ fV v2
                  · by_cases hv2_in1 : v2.1 ∈ fV v1
                    · exfalso
                      apply hne
                      have hs1 : ({v1.1, v2.1} : Finset (Fin k)) ⊆ fV v1 := by
                        intro u hu; simp only [mem_insert, mem_singleton] at hu
                        rcases hu with rfl | rfl; exact hv1m; exact hv2_in1
                      have hs2 : ({v1.1, v2.1} : Finset (Fin k)) ⊆ fV v2 := by
                        intro u hu; simp only [mem_insert, mem_singleton] at hu
                        rcases hu with rfl | rfl; exact hv1_in2; exact hv2m
                      exact (eq_of_subset_of_card_le hs1 (by rw [card_pair hvne, D.hEcard _ he1])).symm.trans
                        (eq_of_subset_of_card_le hs2 (by rw [card_pair hvne, D.hEcard _ he2]))
                    · refine ⟨v2.1, ?_, ?_, by simp [hv2_in1, hv2m]⟩
                      · rw [hO_V v1]; intro h; exact hv2_in1 (mem_of_mem_erase h)
                      · rw [hO_V v2]; exact notMem_erase _ _
                  · refine ⟨v1.1, ?_, ?_, by simp [hv1m, hv1_in2]⟩
                    · rw [hO_V v1]; exact notMem_erase _ _
                    · rw [hO_V v2]; intro h; exact hv1_in2 (mem_of_mem_erase h)
                · obtain ⟨j, hj⟩ := hsym_nonempty e2 (fV v1) he2 he1 hne.symm
                  rw [hO_V v1, hO_other e2 h2M h2s h2V]
                  exact ⟨j, fun h => (mem_sdiff.mp hj).2 (mem_of_mem_erase h), notMem_empty j,
                    by simp [(mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2]⟩
              · obtain ⟨j, hj⟩ := hsym_nonempty e1 e2 he1 he2 hne
                have hO2sub : O e2 ⊆ e2 := by
                  by_cases h2V : e2 ∈ MV
                  · obtain ⟨v, _, rfl⟩ := mem_image.mp h2V; rw [hO_V v]; exact erase_subset _ _
                  · rw [hO_other e2 h2M h2s h2V]; exact empty_subset _
                rw [hO_other e1 h1M h1s h1V]
                exact ⟨j, notMem_empty j, fun h => (mem_sdiff.mp hj).2 (hO2sub h),
                  by simp [(mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2]⟩
  refine ⟨fun x => Finset.univ \ O x, hfits, ?_⟩
  unfold TriDecomp.score
  have hMV_card : MV.card = k - 2 := by
    rw [card_image_of_injective _ hfV_inj, card_univ, Fintype.card_subtype_compl,
        Fintype.card_coe, Fintype.card_fin, D.hEcard estar hestar_E]
  have hk_ge2 : 2 ≤ k := by
    have := card_le_univ estar; rw [D.hEcard estar hestar_E, Fintype.card_fin] at this; exact this
  have hN2 : (D.E.filter (fun e => (Finset.univ \ O e).card + 2 ≤ k)).card = T + 1 := by
    have hEq : D.E.filter (fun e => (Finset.univ \ O e).card + 2 ≤ k) = insert estar M0 := by
      ext e
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨_, hge⟩
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hge
        by_cases h1 : e ∈ M0
        · exact Or.inr h1
        · by_cases h2 : e = estar
          · exact Or.inl h2
          · exfalso
            by_cases h3 : e ∈ MV
            · obtain ⟨v, _, rfl⟩ := mem_image.mp h3; rw [hO_card_V v] at hge; omega
            · rw [hO_other e h1 h2 h3, card_empty] at hge; omega
      · rintro (h | heM)
        · rw [h]
          refine ⟨hestar_E, ?_⟩
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hO_star, D.hEcard estar hestar_E]
          omega
        · refine ⟨hM0_sub heM, ?_⟩
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hO_card_M0 e heM]
          omega
    rw [hEq, card_insert_of_notMem hestar_notM0, hM0_card]
  have hN1 : (D.E.filter (fun e => (Finset.univ \ O e).card < k)).card = R - (T + 1) := by
    have hEq : D.E.filter (fun e => (Finset.univ \ O e).card < k) = insert estar M0 ∪ MV := by
      ext e
      simp only [mem_filter, mem_union, mem_insert]
      constructor
      · rintro ⟨_, hlt⟩
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hlt
        by_cases h1 : e ∈ M0
        · exact Or.inl (Or.inr h1)
        · by_cases h2 : e = estar
          · exact Or.inl (Or.inl h2)
          · by_cases h3 : e ∈ MV
            · exact Or.inr h3
            · rw [hO_other e h1 h2 h3, card_empty] at hlt; omega
      · rintro ((h | heM) | heV)
        · rw [h]
          refine ⟨hestar_E, ?_⟩
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hO_star, D.hEcard estar hestar_E]
          omega
        · refine ⟨hM0_sub heM, ?_⟩
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hO_card_M0 e heM]
          omega
        · obtain ⟨v, _, rfl⟩ := mem_image.mp heV
          refine ⟨hMV_sub_E (mem_image.mpr ⟨v, mem_univ _, rfl⟩), ?_⟩
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hO_card_V v]
          omega
    have hdisj : Disjoint (insert estar M0) MV := by
      rw [disjoint_insert_left]
      exact ⟨hestar_notMV, hMV_disj_M0.symm⟩
    rw [hEq, card_union_of_disjoint hdisj, card_insert_of_notMem hestar_notM0, hM0_card, hMV_card]
    dsimp only [R]; omega
  rw [hN1, hN2]

lemma main_thm {k : Nat} (D : TriDecomp k) (a b : Nat) :
    let T := D.E.card / 3
    let R := k + 2 * T
    let top := max (a * R) (a * (R - (T + 1)) + b * (T + 1))
    (∃ m : Finset (Fin k) → Finset (Fin k), D.fits m ∧ D.score a b m = top) ∧
      ∀ m : Finset (Fin k) → Finset (Fin k), D.fits m → D.score a b m ≤ top := by
  intro T R top
  refine ⟨?_, fun m hm => D.upper_bound a b hm⟩
  by_cases hle : a * (R - (T + 1)) + b * (T + 1) ≤ a * R
  · obtain ⟨m, hm, hsc⟩ := D.exists_score_R a b
    refine ⟨m, hm, ?_⟩
    rw [hsc]
    dsimp only [top, R, T] at hle ⊢
    omega
  · obtain ⟨m, hm, hsc⟩ := D.exists_score_T1 a b
    refine ⟨m, hm, ?_⟩
    rw [hsc]
    dsimp only [top, R, T] at hle ⊢
    omega

end PEqualNP.Outside.L_lib_1779

theorem PEqualNP.Outside.L_lib_1779 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k : Nat, let V := Fin k
  let W := Finset V
  ∀ (E : Finset W) (tri : Bool → W → W),
    E.Nonempty → (∀ e ∈ E, e.card = 2) →
    (∀ b e, e ∈ E → (tri b e).card = 3 ∧ e ⊆ tri b e ∧
      ∀ f : W, f.card = 2 → f ⊆ tri b e → f ∈ E ∧ tri b f = tri b e) →
    (∀ e ∈ E, tri false e ≠ tri true e) →
    let hole := fun (x : W) => x = ∅ ∨ x.card = 1 ∨ ∃ e ∈ E,
      x = tri false e ∨ x = tri true e ∨ x = tri false e ∪ tri true e
    let fits := fun (keep : Bool → W → W) => ∀ x y : W, ¬ hole x → ¬ hole y → x ≠ y →
      ∃ j ∈ keep false x, j ∈ keep true y ∧ (j ∈ x ↔ j ∉ y)
    (∀ v : V, 6 ≤ (E.filter (fun e => v ∈ e)).card) →
    ∀ a b : Nat, let T := E.card/3
    let R := k+2*T
    let score := fun (m : W → W) =>
      a*(E.filter (fun e => (m e).card < k)).card +
      b*(E.filter (fun e => (m e).card + 2 ≤ k)).card
    let top := max (a*R) (a*(R-(T+1)) + b*(T+1))
    (∃ m : W → W, fits (fun _ => m) ∧ score m = top) ∧
      ∀ m : W → W, fits (fun _ => m) → score m ≤ top) := by
  dsimp only
  intro k E tri hEne hEcard htri hdiff hdeg a b
  have hfilter_eq : ∀ {α : Type} (s : Finset α) (P : α → Prop) [d1 : DecidablePred P] [d2 : DecidablePred P],
      @Finset.filter α P d1 s = @Finset.filter α P d2 s := by
    intro α s P d1 d2; ext x; simp
  have hunion_eq : ∀ (A B : Finset (Fin k)),
      @max (Finset (Fin k)) (@Finset.instMax _ (fun x y => Classical.propDecidable (x = y))) A B = A ∪ B := by
    intro A B; ext x; simp
  have hdeg' : ∀ v : Fin k, 6 ≤ (E.filter (fun e => v ∈ e)).card := by
    intro v
    have := hdeg v
    rwa [hfilter_eq E (fun e => v ∈ e) (d1 := fun _ => Classical.propDecidable _) (d2 := inferInstance)] at this
  let D : PEqualNP.Outside.L_lib_1779.TriDecomp k :=
    ⟨E, tri, hEne, hEcard, htri, hdiff, hdeg'⟩
  have hhole_eq : ∀ x : Finset (Fin k),
      (x = ∅ ∨ x.card = 1 ∨ ∃ e ∈ E, x = tri false e ∨ x = tri true e ∨
        x = @max (Finset (Fin k)) (@Finset.instMax _ (fun u v => Classical.propDecidable (u = v)))
          (tri false e) (tri true e)) ↔ D.hole x := by
    intro x
    unfold PEqualNP.Outside.L_lib_1779.TriDecomp.hole
    simp only [hunion_eq, D]
  have hfits_eq : ∀ m : Finset (Fin k) → Finset (Fin k),
      (∀ x y : Finset (Fin k),
        ¬ (x = ∅ ∨ x.card = 1 ∨ ∃ e ∈ E, x = tri false e ∨ x = tri true e ∨
            x = @max (Finset (Fin k)) (@Finset.instMax _ (fun u v => Classical.propDecidable (u = v)))
              (tri false e) (tri true e)) →
        ¬ (y = ∅ ∨ y.card = 1 ∨ ∃ e ∈ E, y = tri false e ∨ y = tri true e ∨
            y = @max (Finset (Fin k)) (@Finset.instMax _ (fun u v => Classical.propDecidable (u = v)))
              (tri false e) (tri true e)) →
        x ≠ y → ∃ j ∈ m x, j ∈ m y ∧ (j ∈ x ↔ j ∉ y)) ↔ D.fits m := by
    intro m
    unfold PEqualNP.Outside.L_lib_1779.TriDecomp.fits
    simp only [hhole_eq]
  have hscore_eq : ∀ m : Finset (Fin k) → Finset (Fin k),
      a * (@Finset.filter _ (fun e => (m e).card < k) (fun _ => Classical.propDecidable _) E).card +
      b * (@Finset.filter _ (fun e => (m e).card + 2 ≤ k) (fun _ => Classical.propDecidable _) E).card =
      D.score a b m := by
    intro m
    unfold PEqualNP.Outside.L_lib_1779.TriDecomp.score
    rw [hfilter_eq E (fun e => (m e).card < k) (d1 := fun _ => Classical.propDecidable _) (d2 := inferInstance),
        hfilter_eq E (fun e => (m e).card + 2 ≤ k) (d1 := fun _ => Classical.propDecidable _) (d2 := inferInstance)]
  obtain ⟨⟨m, hm, hsc⟩, hub⟩ := PEqualNP.Outside.L_lib_1779.main_thm D a b
  refine ⟨⟨m, (hfits_eq m).mpr hm, ?_⟩, fun m' hm' => ?_⟩
  · rw [hscore_eq m]; exact hsc
  · rw [hscore_eq m']; exact hub m' ((hfits_eq m').mp hm')
