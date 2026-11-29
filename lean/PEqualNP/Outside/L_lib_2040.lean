import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2040

open Finset

variable [inst : ∀ P : Prop, Decidable P]

theorem prop4 {xu xv yu yv pu pv qu qv au av : Prop} (h1 : ¬(xu ↔ yu)) (h2 : ¬(xv ↔ yv))
    (h3 : ¬(pu ↔ qu)) (h4 : ¬(pv ↔ qv)) (h5 : xu ↔ pu) (h6 : ¬(xv ↔ pv)) :
    ¬ ((((xu ↔ au) ∧ (xv ↔ av)) ∨ ((yu ↔ au) ∧ (yv ↔ av))) ↔
      (((pu ↔ au) ∧ (pv ↔ av)) ∨ ((qu ↔ au) ∧ (qv ↔ av)))) := by
  have hyu : yu ↔ ¬xu := (not_iff.1 h1).symm
  have hyv : yv ↔ ¬xv := (not_iff.1 h2).symm
  have hpv : pv ↔ ¬xv := (not_iff.1 h6).symm
  have hqu : qu ↔ ¬xu := (not_iff.1 h3).symm.trans (not_congr h5.symm)
  have hqv : qv ↔ xv := ((not_iff.1 h4).symm.trans (not_congr hpv)).trans not_not
  rw [hyu, hyv, ← h5, hpv, hqu, hqv]
  by_cases a : xu <;> by_cases b : xv <;> by_cases c : au <;> by_cases e : av <;> simp [a, b, c, e]

theorem mem_vary {k : Nat} {x y : Finset (Fin k)} {i : Fin k} :
    i ∈ (x \ y) ∪ (y \ x) ↔ ¬ (i ∈ x ↔ i ∈ y) := by
  simp only [mem_union, mem_sdiff]
  tauto

theorem inter_ne {k : Nat} {z z' e : Finset (Fin k)} {i : Fin k} (hi : i ∈ e)
    (h : ¬ (i ∈ z ↔ i ∈ z')) : z ∩ e ≠ z' ∩ e := by
  intro he
  have h2 := Finset.ext_iff.1 he i
  simp only [mem_inter] at h2
  tauto

theorem inter_single {k : Nat} (z : Finset (Fin k)) (i : Fin k) :
    z ∩ {i} = if i ∈ z then {i} else ∅ := by
  split_ifs with h
  · exact inter_singleton_of_mem h
  · exact disjoint_iff_inter_eq_empty.1 (disjoint_singleton_right.2 h)

theorem pat {k : Nat} {z a : Finset (Fin k)} {u v : Fin k} (ha : a ⊆ {u, v}) :
    z ∩ {u, v} = a ↔ ((u ∈ z ↔ u ∈ a) ∧ (v ∈ z ↔ v ∈ a)) := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨hu, hv⟩
    ext j
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hj, rfl | rfl⟩
      · exact hu.1 hj
      · exact hv.1 hj
    · intro hj
      have h := ha hj
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact ⟨hu.2 hj, Or.inl rfl⟩
      · exact ⟨hv.2 hj, Or.inr rfl⟩

theorem keys_edge {k : Nat} {E : Finset (Finset (Fin k))} {U : Finset (Fin k × Bool)} :
    ∀ e ∈ E, ∀ a, a ⊆ e → (e, a) ∈ ((E.biUnion (fun e => e.powerset.image (fun a => (e,a)))) ∪
      U.image (fun u => (({u.1} : Finset (Fin k)), if u.2 then ({u.1} : Finset (Fin k)) else ∅))) := by
  intro e he a ha
  apply mem_union_left
  rw [mem_biUnion]
  exact ⟨e, he, mem_image.2 ⟨a, mem_powerset.2 ha, rfl⟩⟩

theorem keys_unary {k : Nat} {E : Finset (Finset (Fin k))} {U : Finset (Fin k × Bool)} :
    ∀ u ∈ U, (({u.1} : Finset (Fin k)), if u.2 then ({u.1} : Finset (Fin k)) else ∅) ∈
      ((E.biUnion (fun e => e.powerset.image (fun a => (e,a)))) ∪
      U.image (fun u => (({u.1} : Finset (Fin k)), if u.2 then ({u.1} : Finset (Fin k)) else ∅))) := by
  intro u hu
  exact mem_union_right _ (mem_image.2 ⟨u, hu, rfl⟩)

theorem keys_cases {k : Nat} {E : Finset (Finset (Fin k))} {U : Finset (Fin k × Bool)} :
    ∀ κ ∈ ((E.biUnion (fun e => e.powerset.image (fun a => (e,a)))) ∪
      U.image (fun u => (({u.1} : Finset (Fin k)), if u.2 then ({u.1} : Finset (Fin k)) else ∅))),
      (κ.1 ∈ E ∧ κ.2 ⊆ κ.1) ∨
        ∃ u ∈ U, κ = (({u.1} : Finset (Fin k)), if u.2 then ({u.1} : Finset (Fin k)) else ∅) := by
  intro κ hκ
  rcases mem_union.1 hκ with h | h
  · left
    obtain ⟨e, he, h⟩ := mem_biUnion.1 h
    obtain ⟨a, ha, rfl⟩ := mem_image.1 h
    exact ⟨he, mem_powerset.1 ha⟩
  · right
    obtain ⟨u, hu, rfl⟩ := mem_image.1 h
    exact ⟨u, hu, rfl⟩

theorem no_collide {k d t : Nat} {P : Finset (Finset (Fin k) × Finset (Fin k))}
    {read : Finset (Finset (Fin k) × Finset (Fin k)) → Finset (Finset (Fin k) × Finset (Fin k)) →
      Finset (Finset (Fin k)) → Prop}
    (hr : ∀ x y : Finset (Fin k), d ≤ ((x \ y) ∪ (y \ x)).card →
        ∀ F : Finset (Finset (Fin k) × Finset (Fin k)), F ⊆ P → F.card < t →
          ∀ C : Finset (Finset (Fin k)),
            read F ((P \ F).filter (fun p => x ∩ p.1 = p.2 ∨ y ∩ p.1 = p.2)) C ↔ x ∈ C ∨ y ∈ C)
    {x y x' y' : Finset (Fin k)} (h1 : d ≤ ((x \ y) ∪ (y \ x)).card)
    (h2 : d ≤ ((x' \ y') ∪ (y' \ x')).card)
    {F : Finset (Finset (Fin k) × Finset (Fin k))} (hFP : F ⊆ P) (hFt : F.card < t)
    (hs : ∀ κ ∈ P, κ ∉ F →
      ((x ∩ κ.1 = κ.2 ∨ y ∩ κ.1 = κ.2) ↔ (x' ∩ κ.1 = κ.2 ∨ y' ∩ κ.1 = κ.2)))
    (C : Finset (Finset (Fin k))) : (x ∈ C ∨ y ∈ C) ↔ (x' ∈ C ∨ y' ∈ C) := by
  rw [← hr x y h1 F hFP hFt C, ← hr x' y' h2 F hFP hFt C]
  have h3 : (P \ F).filter (fun p => x ∩ p.1 = p.2 ∨ y ∩ p.1 = p.2) =
      (P \ F).filter (fun p => x' ∩ p.1 = p.2 ∨ y' ∩ p.1 = p.2) := by
    apply Finset.filter_congr
    intro κ hκ
    rw [mem_sdiff] at hκ
    exact hs κ hκ.1 hκ.2
  rw [h3]

theorem split_iff {k : Nat} {A D S a : Finset (Fin k)} (hAD : A ⊆ D)
    (h : Disjoint S A ∨ Disjoint S (D \ A)) :
    (A ∩ S = a ∨ (D \ A) ∩ S = a) ↔ ((∅ : Finset (Fin k)) ∩ S = a ∨ D ∩ S = a) := by
  rcases h with h | h
  · have h1 : A ∩ S = ∅ := disjoint_iff_inter_eq_empty.1 (disjoint_comm.1 h)
    have h2 : (D \ A) ∩ S = D ∩ S := by
      ext j
      simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨⟨h3, _⟩, h4⟩
        exact ⟨h3, h4⟩
      · rintro ⟨h3, h4⟩
        exact ⟨⟨h3, fun h5 => disjoint_left.1 h h4 h5⟩, h4⟩
    rw [h1, h2, empty_inter]
  · have h1 : (D \ A) ∩ S = ∅ := disjoint_iff_inter_eq_empty.1 (disjoint_comm.1 h)
    have h2 : A ∩ S = D ∩ S := by
      ext j
      simp only [mem_inter]
      constructor
      · rintro ⟨h3, h4⟩
        exact ⟨hAD h3, h4⟩
      · rintro ⟨h3, h4⟩
        by_contra h5
        exact disjoint_left.1 h h4 (mem_sdiff.2 ⟨h3, fun h6 => h5 ⟨h6, h4⟩⟩)
    rw [h1, h2, empty_inter, or_comm]

theorem fwd1 {k d t : Nat} {P : Finset (Finset (Fin k) × Finset (Fin k))}
    {read : Finset (Finset (Fin k) × Finset (Fin k)) → Finset (Finset (Fin k) × Finset (Fin k)) →
      Finset (Finset (Fin k)) → Prop}
    (hr : ∀ x y : Finset (Fin k), d ≤ ((x \ y) ∪ (y \ x)).card →
        ∀ F : Finset (Finset (Fin k) × Finset (Fin k)), F ⊆ P → F.card < t →
          ∀ C : Finset (Finset (Fin k)),
            read F ((P \ F).filter (fun p => x ∩ p.1 = p.2 ∨ y ∩ p.1 = p.2)) C ↔ x ∈ C ∨ y ∈ C)
    {E : Finset (Finset (Fin k))} {U : Finset (Fin k × Bool)} (hE : ∀ e ∈ E, e.card = 2)
    (hPe : ∀ e ∈ E, ∀ a, a ⊆ e → (e, a) ∈ P)
    (hPc : ∀ κ ∈ P, (κ.1 ∈ E ∧ κ.2 ⊆ κ.1) ∨
        ∃ u ∈ U, κ = (({u.1} : Finset (Fin k)), if u.2 then ({u.1} : Finset (Fin k)) else ∅))
    (D : Finset (Fin k)) (hD : D.card = d) (A : Finset (Fin k)) (hAD : A ⊆ D) (hA : A.Nonempty)
    (hDA : (D \ A).Nonempty) :
    t ≤ 4 * (E.filter (fun e => e ⊆ D ∧ ¬ Disjoint e A ∧ ¬ Disjoint e (D \ A))).card := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨X, hX⟩ : ∃ X : Finset (Finset (Fin k)),
      X = E.filter (fun e => e ⊆ D ∧ ¬ Disjoint e A ∧ ¬ Disjoint e (D \ A)) := ⟨_, rfl⟩
  rw [← hX] at hlt
  obtain ⟨F, hF⟩ : ∃ F : Finset (Finset (Fin k) × Finset (Fin k)),
      F = X.biUnion (fun e => e.powerset.image (fun a => (e, a))) := ⟨_, rfl⟩
  have hFP : F ⊆ P := by
    intro κ hκ
    rw [hF, mem_biUnion] at hκ
    obtain ⟨e, he, hκ⟩ := hκ
    rw [mem_image] at hκ
    obtain ⟨a, ha, rfl⟩ := hκ
    rw [hX, mem_filter] at he
    exact hPe e he.1 a (mem_powerset.1 ha)
  have hFc : F.card < t := by
    have h3 : F.card ≤ X.card * 4 := by
      rw [hF]
      calc _ ≤ ∑ e ∈ X, (e.powerset.image (fun a => (e, a))).card := card_biUnion_le
        _ ≤ ∑ _e ∈ X, 4 := by
          apply sum_le_sum
          intro e he
          rw [hX, mem_filter] at he
          refine le_trans card_image_le ?_
          rw [card_powerset, hE e he.1]
          exact Nat.le_refl _
        _ = X.card * 4 := sum_const_nat (fun _ _ => rfl)
    exact lt_of_le_of_lt (h3.trans (le_of_eq (Nat.mul_comm _ _))) hlt
  have hv1 : d ≤ ((A \ (D \ A)) ∪ ((D \ A) \ A)).card := by
    have h3 : (A \ (D \ A)) ∪ ((D \ A) \ A) = D := by
      ext j
      rw [mem_vary, mem_sdiff]
      have := @hAD j
      tauto
    rw [h3, hD]
  have hv2 : d ≤ (((∅ : Finset (Fin k)) \ D) ∪ (D \ ∅)).card := by
    rw [empty_sdiff, sdiff_empty, empty_union, hD]
  have key := no_collide hr hv1 hv2 hFP hFc ?_ {A}
  · rcases key.1 (Or.inl (mem_singleton_self A)) with h | h
    · rw [mem_singleton] at h
      rw [← h] at hA
      exact not_nonempty_empty hA
    · rw [mem_singleton] at h
      rw [h, sdiff_self] at hDA
      exact not_nonempty_empty hDA
  · intro κ hκ hκF
    apply split_iff hAD
    rcases hPc κ hκ with ⟨he, ha⟩ | ⟨u, _, rfl⟩
    · by_contra hn
      rw [not_or, not_disjoint_iff, not_disjoint_iff] at hn
      obtain ⟨⟨u, hu1, hu2⟩, ⟨v, hv1', hv2'⟩⟩ := hn
      have hnX : κ.1 ∉ X := by
        intro hX'
        apply hκF
        rw [hF]
        exact mem_biUnion.2 ⟨κ.1, hX', mem_image.2 ⟨κ.2, mem_powerset.2 ha, rfl⟩⟩
      have hnD : ¬ κ.1 ⊆ D := by
        intro hsub
        apply hnX
        rw [hX]
        exact mem_filter.2 ⟨he, hsub, not_disjoint_iff.2 ⟨u, hu1, hu2⟩,
          not_disjoint_iff.2 ⟨v, hv1', hv2'⟩⟩
      rw [not_subset] at hnD
      obtain ⟨w, hw1, hw2⟩ := hnD
      have h3 : 2 < κ.1.card := by
        rw [two_lt_card_iff]
        refine ⟨u, v, w, hu1, hv1', hw1, ?_, ?_, ?_⟩
        · rintro rfl
          exact (mem_sdiff.1 hv2').2 hu2
        · rintro rfl
          exact hw2 (hAD hu2)
        · rintro rfl
          exact hw2 (mem_sdiff.1 hv2').1
      rw [hE _ he] at h3
      exact lt_irrefl _ h3
    · dsimp only
      by_cases hi : u.1 ∈ A
      · right
        rw [disjoint_singleton_left, mem_sdiff]
        tauto
      · left
        rw [disjoint_singleton_left]
        exact hi

theorem vary_ge {k d : Nat} {D s1 s : Finset (Fin k)} {i : Fin k} (hiD : i ∉ D) (hD : D.card = d)
    (hs : s ⊆ {i}) : d ≤ (((D ∪ s1) \ s) ∪ (s \ (D ∪ s1))).card := by
  rw [← hD]
  apply card_le_card
  intro j hj
  apply mem_union_left
  rw [mem_sdiff]
  refine ⟨mem_union_left _ hj, fun h => ?_⟩
  have h2 := hs h
  rw [mem_singleton] at h2
  subst h2
  exact hiD hj

theorem fwd2 {k d t : Nat} {P : Finset (Finset (Fin k) × Finset (Fin k))}
    {read : Finset (Finset (Fin k) × Finset (Fin k)) → Finset (Finset (Fin k) × Finset (Fin k)) →
      Finset (Finset (Fin k)) → Prop}
    (hr : ∀ x y : Finset (Fin k), d ≤ ((x \ y) ∪ (y \ x)).card →
        ∀ F : Finset (Finset (Fin k) × Finset (Fin k)), F ⊆ P → F.card < t →
          ∀ C : Finset (Finset (Fin k)),
            read F ((P \ F).filter (fun p => x ∩ p.1 = p.2 ∨ y ∩ p.1 = p.2)) C ↔ x ∈ C ∨ y ∈ C)
    (hd : 2 ≤ d) {E : Finset (Finset (Fin k))} {U : Finset (Fin k × Bool)}
    (hPe : ∀ e ∈ E, ∀ a, a ⊆ e → (e, a) ∈ P)
    (hPu : ∀ u ∈ U, (({u.1} : Finset (Fin k)), if u.2 then ({u.1} : Finset (Fin k)) else ∅) ∈ P)
    (hPc : ∀ κ ∈ P, (κ.1 ∈ E ∧ κ.2 ⊆ κ.1) ∨
        ∃ u ∈ U, κ = (({u.1} : Finset (Fin k)), if u.2 then ({u.1} : Finset (Fin k)) else ∅))
    (i : Fin k) (D : Finset (Fin k)) (hiD : i ∉ D) (hD : D.card = d) (b : Bool) :
    t ≤ (if (i,b) ∈ U then 1 else 0) + (E.filter (fun e => i ∈ e)).card +
          (E.filter (fun e => i ∈ e ∧ ¬ Disjoint e D)).card := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨s0, hs0⟩ : ∃ s : Finset (Fin k), s = if b then {i} else ∅ := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s : Finset (Fin k), s = if b then ∅ else {i} := ⟨_, rfl⟩
  have hs0i : s0 ⊆ {i} := by
    subst hs0
    cases b <;> simp
  have hs1i : s1 ⊆ {i} := by
    subst hs1
    cases b <;> simp
  have hne01 : s0 ≠ s1 := by
    subst hs0
    subst hs1
    cases b <;> simp
  obtain ⟨F, hF⟩ : ∃ F : Finset (Finset (Fin k) × Finset (Fin k)),
      F = (if (i,b) ∈ U then {(({i} : Finset (Fin k)), s0)} else ∅) ∪
        (E.filter (fun e => i ∈ e)).biUnion
          (fun e => {(e, s0 ∩ e)} ∪ (if ¬ Disjoint e D then {(e, s1 ∩ e)} else ∅)) := ⟨_, rfl⟩
  have mU : (i,b) ∈ U → (({i} : Finset (Fin k)), s0) ∈ F := by
    intro hU
    rw [hF]
    apply mem_union_left
    rw [if_pos hU]
    exact mem_singleton_self _
  have m0 : ∀ e ∈ E, i ∈ e → (e, s0 ∩ e) ∈ F := by
    intro e he hie
    rw [hF]
    apply mem_union_right
    rw [mem_biUnion]
    exact ⟨e, mem_filter.2 ⟨he, hie⟩, mem_union_left _ (mem_singleton_self _)⟩
  have m1 : ∀ e ∈ E, i ∈ e → ¬ Disjoint e D → (e, s1 ∩ e) ∈ F := by
    intro e he hie hnd
    rw [hF]
    apply mem_union_right
    rw [mem_biUnion]
    refine ⟨e, mem_filter.2 ⟨he, hie⟩, mem_union_right _ ?_⟩
    rw [if_pos hnd]
    exact mem_singleton_self _
  have hFP : F ⊆ P := by
    intro κ hκ
    rw [hF, mem_union] at hκ
    rcases hκ with h | h
    · split_ifs at h with hU
      · rw [mem_singleton] at h
        rw [h, hs0]
        exact hPu (i, b) hU
      · simp at h
    · rw [mem_biUnion] at h
      obtain ⟨e, he, h⟩ := h
      rw [mem_filter] at he
      rw [mem_union] at h
      rcases h with h | h
      · rw [mem_singleton] at h
        rw [h]
        exact hPe e he.1 _ inter_subset_right
      · by_cases hnd : ¬ Disjoint e D
        · rw [if_pos hnd, mem_singleton] at h
          rw [h]
          exact hPe e he.1 _ inter_subset_right
        · rw [if_neg hnd] at h
          simp at h
  have hFt : F.card < t := by
    refine lt_of_le_of_lt ?_ hlt
    rw [hF]
    refine le_trans (card_union_le _ _) ?_
    rw [add_assoc]
    apply add_le_add
    · split_ifs <;> simp
    · refine le_trans card_biUnion_le ?_
      have hB : E.filter (fun e => i ∈ e ∧ ¬ Disjoint e D) =
          (E.filter (fun e => i ∈ e)).filter (fun e => ¬ Disjoint e D) := by
        ext e
        simp only [mem_filter, and_assoc]
      have h3 : (E.filter (fun e => i ∈ e)).card + (E.filter (fun e => i ∈ e ∧ ¬ Disjoint e D)).card
          = ∑ e ∈ E.filter (fun e => i ∈ e), (1 + if ¬ Disjoint e D then 1 else 0) := by
        rw [hB, sum_add_distrib, ← card_filter, ← card_eq_sum_ones]
      rw [h3]
      apply sum_le_sum
      intro e _
      refine le_trans (card_union_le _ _) ?_
      rw [card_singleton]
      split_ifs <;> simp
  have hdisj : ∀ S : Finset (Fin k), Disjoint S D → (D ∪ s1) ∩ S = s1 ∩ S := by
    intro S hS
    ext j
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hj | hj, hjS⟩
      · exact absurd hj (disjoint_left.1 hS hjS)
      · exact ⟨hj, hjS⟩
    · rintro ⟨hj, hjS⟩
      exact ⟨Or.inr hj, hjS⟩
  have hs : ∀ κ ∈ P, κ ∉ F → (((D ∪ s1) ∩ κ.1 = κ.2 ∨ s1 ∩ κ.1 = κ.2) ↔
      ((D ∪ s1) ∩ κ.1 = κ.2 ∨ s0 ∩ κ.1 = κ.2)) := by
    intro κ hκ hκF
    by_cases hiS : i ∈ κ.1
    · rcases hPc κ hκ with ⟨he, _⟩ | ⟨u, hu, hκu⟩
      · constructor
        · rintro (h | h)
          · exact Or.inl h
          · left
            by_cases hnd : Disjoint κ.1 D
            · rw [hdisj _ hnd]
              exact h
            · exfalso
              apply hκF
              have h4 := m1 κ.1 he hiS hnd
              rw [h] at h4
              exact h4
        · rintro (h | h)
          · exact Or.inl h
          · exfalso
            apply hκF
            have h4 := m0 κ.1 he hiS
            rw [h] at h4
            exact h4
      · subst hκu
        obtain ⟨u1, u2⟩ := u
        dsimp only at hiS hu hκF ⊢
        rw [mem_singleton] at hiS
        subst hiS
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · left
            rw [hdisj _ (disjoint_singleton_left.2 hiD)]
            exact h
        · rintro (h | h)
          · exact Or.inl h
          · exfalso
            rw [inter_eq_left.2 hs0i, hs0] at h
            have hb : u2 = b := by
              cases b <;> cases u2 <;> first | rfl | simp at h
            subst hb
            apply hκF
            have h4 := mU hu
            rw [hs0] at h4
            exact h4
    · have e0 : s0 ∩ κ.1 = ∅ := disjoint_iff_inter_eq_empty.1 (disjoint_left.2 fun j hj hjS => by
        have h4 := hs0i hj
        rw [mem_singleton] at h4
        subst h4
        exact hiS hjS)
      have e1 : s1 ∩ κ.1 = ∅ := disjoint_iff_inter_eq_empty.1 (disjoint_left.2 fun j hj hjS => by
        have h4 := hs1i hj
        rw [mem_singleton] at h4
        subst h4
        exact hiS hjS)
      rw [e0, e1]
  have hv1 := vary_ge (s1 := s1) hiD hD hs1i
  have hv2 := vary_ge (s1 := s1) hiD hD hs0i
  have key := no_collide hr hv1 hv2 hFP hFt hs {s1}
  rcases key.1 (Or.inr (mem_singleton_self _)) with h | h
  · rw [mem_singleton] at h
    have hDs : D ⊆ s1 := by
      rw [← h]
      exact subset_union_left
    obtain ⟨j, hj⟩ := card_pos.1 (by rw [hD]; exact Nat.lt_of_lt_of_le Nat.zero_lt_two hd : 0 < D.card)
    have h4 := hs1i (hDs hj)
    rw [mem_singleton] at h4
    subst h4
    exact hiD hj
  · rw [mem_singleton] at h
    exact hne01 h

theorem caseA {k d t : Nat} {P : Finset (Finset (Fin k) × Finset (Fin k))}
    {E : Finset (Finset (Fin k))} {U : Finset (Fin k × Bool)} (hE : ∀ e ∈ E, e.card = 2)
    (hPe : ∀ e ∈ E, ∀ a, a ⊆ e → (e, a) ∈ P)
    (hPu : ∀ u ∈ U, (({u.1} : Finset (Fin k)), if u.2 then ({u.1} : Finset (Fin k)) else ∅) ∈ P)
    (h2 : ∀ (i : Fin k) (D : Finset (Fin k)), i ∉ D → D.card = d → ∀ b : Bool,
        t ≤ (if (i,b) ∈ U then 1 else 0) + (E.filter (fun e => i ∈ e)).card +
          (E.filter (fun e => i ∈ e ∧ ¬ Disjoint e D)).card)
    {F : Finset (Finset (Fin k) × Finset (Fin k))} {x y w w' : Finset (Fin k)}
    (hxy : d ≤ ((x \ y) ∪ (y \ x)).card) {i : Fin k} (hi : i ∈ x ↔ i ∈ y) (hw : i ∈ w ↔ i ∉ x)
    (hs : ∀ κ ∈ P, κ ∉ F →
      ((x ∩ κ.1 = κ.2 ∨ y ∩ κ.1 = κ.2) ↔ (w ∩ κ.1 = κ.2 ∨ w' ∩ κ.1 = κ.2))) :
    t ≤ F.card := by
  have inF : ∀ S a, (S, a) ∈ P → ¬ ((x ∩ S = a ∨ y ∩ S = a) ↔ (w ∩ S = a ∨ w' ∩ S = a)) →
      (S, a) ∈ F := fun S a hκ hn => by_contra fun h => hn (hs _ hκ h)
  obtain ⟨D, hDv, hD⟩ := exists_subset_card_eq hxy
  have hiD : i ∉ D := fun h => (mem_vary.1 (hDv h)) hi
  obtain ⟨b, hb⟩ : ∃ b : Bool, (b = true ↔ i ∉ x) := ⟨decide (i ∉ x), by simp⟩
  refine le_trans (h2 i D hiD hD b) ?_
  have hsplit : (F.filter (fun κ => κ.1 = {i})) ∪
      ((E.filter (fun e => i ∈ e)).biUnion (fun e => F.filter (fun κ => κ.1 = e))) ⊆ F := by
    intro κ hκ
    rcases mem_union.1 hκ with h | h
    · exact (mem_filter.1 h).1
    · obtain ⟨e, _, h⟩ := mem_biUnion.1 h
      exact (mem_filter.1 h).1
  have hdisj1 : Disjoint (F.filter (fun κ => κ.1 = {i}))
      ((E.filter (fun e => i ∈ e)).biUnion (fun e => F.filter (fun κ => κ.1 = e))) := by
    rw [disjoint_left]
    intro κ h1 h3
    obtain ⟨e, he, h3⟩ := mem_biUnion.1 h3
    have c1 := (mem_filter.1 h1).2
    have c2 := (mem_filter.1 h3).2
    have h4 := hE e (mem_filter.1 he).1
    rw [← c2, c1, card_singleton] at h4
    exact absurd h4 (by simp)
  have hdisj2 : ((E.filter (fun e => i ∈ e) : Finset (Finset (Fin k))) :
      Set (Finset (Fin k))).PairwiseDisjoint (fun e => F.filter (fun κ => κ.1 = e)) := by
    intro e1 _ e2 _ hne
    refine disjoint_left.2 ?_
    intro κ h1 h3
    exact hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h3).2)
  have hcard := card_le_card hsplit
  rw [card_union_of_disjoint hdisj1, card_biUnion hdisj2] at hcard
  refine le_trans ?_ hcard
  have hE2 : (E.filter (fun e => i ∈ e ∧ ¬ Disjoint e D)) =
      ((E.filter (fun e => i ∈ e)).filter (fun e => ¬ Disjoint e D)) := by
    ext e
    simp only [mem_filter, and_assoc]
  rw [hE2, add_assoc]
  apply add_le_add
  · by_cases hU : (i, b) ∈ U
    · rw [if_pos hU]
      have hu : x ∩ {i} ≠ (if b then {i} else ∅) ∧ y ∩ {i} ≠ (if b then {i} else ∅) ∧
          w ∩ {i} = (if b then {i} else ∅) := by
        rw [inter_single, inter_single, inter_single]
        by_cases hix : i ∈ x
        · have hiy : i ∈ y := hi.1 hix
          have hiw : i ∉ w := fun h => hw.1 h hix
          have hbf : b = false := by
            cases b
            · rfl
            · exact absurd (hb.1 rfl) (not_not.2 hix)
          subst hbf
          simp [hix, hiy, hiw]
        · have hiy : i ∉ y := fun h => hix (hi.2 h)
          have hiw : i ∈ w := hw.2 hix
          have hbt : b = true := hb.2 hix
          subst hbt
          simp [hix, hiy, hiw]
      have hk := inF {i} (if b then {i} else ∅) (hPu (i, b) hU)
        (fun h => (h.2 (Or.inl hu.2.2)).elim hu.1 hu.2.1)
      exact card_pos.2 ⟨_, mem_filter.2 ⟨hk, rfl⟩⟩
    · rw [if_neg hU]
      exact Nat.zero_le _
  · have h3 : (E.filter (fun e => i ∈ e)).card +
        ((E.filter (fun e => i ∈ e)).filter (fun e => ¬ Disjoint e D)).card
        = ∑ e ∈ E.filter (fun e => i ∈ e), (1 + if ¬ Disjoint e D then 1 else 0) := by
      rw [sum_add_distrib, ← card_filter, ← card_eq_sum_ones]
    rw [h3]
    apply sum_le_sum
    intro e he
    rw [mem_filter] at he
    obtain ⟨heE, hie⟩ := he
    have n1 : x ∩ e ≠ w ∩ e := inter_ne hie (by tauto)
    have n2 : y ∩ e ≠ w ∩ e := inter_ne hie (by tauto)
    have k1 : (e, w ∩ e) ∈ F.filter (fun κ => κ.1 = e) :=
      mem_filter.2 ⟨inF e (w ∩ e) (hPe e heE _ inter_subset_right)
        (fun h => (h.2 (Or.inl rfl)).elim n1 n2), rfl⟩
    by_cases hnd : ¬ Disjoint e D
    · rw [if_pos hnd]
      obtain ⟨j, hje, hjD⟩ := not_disjoint_iff.1 hnd
      have nxy : x ∩ e ≠ y ∩ e := inter_ne hje (mem_vary.1 (hDv hjD))
      have hlt : 1 < (F.filter (fun κ => κ.1 = e)).card := by
        by_cases hc : w' ∩ e = x ∩ e
        · have nwy : w ∩ e ≠ y ∩ e := inter_ne hie (by tauto)
          have k2 : (e, y ∩ e) ∈ F.filter (fun κ => κ.1 = e) :=
            mem_filter.2 ⟨inF e (y ∩ e) (hPe e heE _ inter_subset_right)
              (fun h => (h.1 (Or.inr rfl)).elim nwy (fun h' => nxy (hc.symm.trans h'))), rfl⟩
          exact one_lt_card.2 ⟨_, k1, _, k2, fun h => nwy (Prod.mk.inj h).2⟩
        · have nwx : w ∩ e ≠ x ∩ e := inter_ne hie (by tauto)
          have k2 : (e, x ∩ e) ∈ F.filter (fun κ => κ.1 = e) :=
            mem_filter.2 ⟨inF e (x ∩ e) (hPe e heE _ inter_subset_right)
              (fun h => (h.1 (Or.inl rfl)).elim nwx hc), rfl⟩
          exact one_lt_card.2 ⟨_, k1, _, k2, fun h => nwx (Prod.mk.inj h).2⟩
      exact hlt
    · rw [if_neg hnd, Nat.add_zero]
      exact card_pos.2 ⟨_, k1⟩

theorem propC {X Y X' Y' : Prop} (h : X ↔ Y) (h3 : ¬((X ↔ Y) ∧ ((X' ↔ ¬X) ∨ (Y' ↔ ¬X)))) :
    (X' ↔ X) ∧ (Y' ↔ X) := by
  by_cases a : X <;> by_cases b : Y <;> by_cases c : X' <;> by_cases e : Y' <;> simp_all

theorem propA {X Y X' Y' : Prop} (fa : (X ↔ Y) → (X' ↔ X) ∧ (Y' ↔ X))
    (fb : (X' ↔ Y') → (X ↔ X') ∧ (Y ↔ X')) (h5 : ¬(¬(X ↔ Y) ∧ (X ↔ X'))) :
    (X' ↔ Y) ∧ (Y' ↔ X) := by
  by_cases a : X <;> by_cases b : Y <;> by_cases c : X' <;> by_cases e : Y' <;> simp_all

theorem propB {X Y X' Y' : Prop} (fa : (X ↔ Y) → (X' ↔ X) ∧ (Y' ↔ X))
    (fb : (X' ↔ Y') → (X ↔ X') ∧ (Y ↔ X')) (h5 : ¬(¬(X ↔ Y) ∧ ¬(X ↔ X'))) :
    (X' ↔ X) ∧ (Y' ↔ Y) := by
  by_cases a : X <;> by_cases b : Y <;> by_cases c : X' <;> by_cases e : Y' <;> simp_all

theorem core {k d t : Nat} (hd : 2 ≤ d) {P : Finset (Finset (Fin k) × Finset (Fin k))}
    {E : Finset (Finset (Fin k))} {U : Finset (Fin k × Bool)} (hE : ∀ e ∈ E, e.card = 2)
    (hPe : ∀ e ∈ E, ∀ a, a ⊆ e → (e, a) ∈ P)
    (hPu : ∀ u ∈ U, (({u.1} : Finset (Fin k)), if u.2 then ({u.1} : Finset (Fin k)) else ∅) ∈ P)
    (h1 : ∀ D : Finset (Fin k), D.card = d → ∀ A : Finset (Fin k), A ⊆ D → A.Nonempty →
        (D \ A).Nonempty →
        t ≤ 4 * (E.filter (fun e => e ⊆ D ∧ ¬ Disjoint e A ∧ ¬ Disjoint e (D \ A))).card)
    (h2 : ∀ (i : Fin k) (D : Finset (Fin k)), i ∉ D → D.card = d → ∀ b : Bool,
        t ≤ (if (i,b) ∈ U then 1 else 0) + (E.filter (fun e => i ∈ e)).card +
          (E.filter (fun e => i ∈ e ∧ ¬ Disjoint e D)).card)
    {F : Finset (Finset (Fin k) × Finset (Fin k))} {x y x' y' : Finset (Fin k)}
    (hxy : d ≤ ((x \ y) ∪ (y \ x)).card) (hxy' : d ≤ ((x' \ y') ∪ (y' \ x')).card)
    (hs : ∀ κ ∈ P, κ ∉ F →
      ((x ∩ κ.1 = κ.2 ∨ y ∩ κ.1 = κ.2) ↔ (x' ∩ κ.1 = κ.2 ∨ y' ∩ κ.1 = κ.2)))
    (hne : ¬ ((x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x))) : t ≤ F.card := by
  by_cases hA : ∃ i, (i ∈ x ↔ i ∈ y) ∧ ((i ∈ x' ↔ i ∉ x) ∨ (i ∈ y' ↔ i ∉ x))
  · obtain ⟨i, hi, hw | hw⟩ := hA
    · exact caseA hE hPe hPu h2 hxy hi hw hs
    · exact caseA hE hPe hPu h2 hxy hi hw (fun κ hκ hF => (hs κ hκ hF).trans or_comm)
  by_cases hB : ∃ i, (i ∈ x' ↔ i ∈ y') ∧ ((i ∈ x ↔ i ∉ x') ∨ (i ∈ y ↔ i ∉ x'))
  · obtain ⟨i, hi, hw | hw⟩ := hB
    · exact caseA hE hPe hPu h2 hxy' hi hw (fun κ hκ hF => (hs κ hκ hF).symm)
    · exact caseA hE hPe hPu h2 hxy' hi hw (fun κ hκ hF => (hs κ hκ hF).symm.trans or_comm)
  have fa : ∀ i, (i ∈ x ↔ i ∈ y) → (i ∈ x' ↔ i ∈ x) ∧ (i ∈ y' ↔ i ∈ x) := by
    intro i h
    exact propC h (not_exists.1 hA i)
  have fb : ∀ i, (i ∈ x' ↔ i ∈ y') → (i ∈ x ↔ i ∈ x') ∧ (i ∈ y ↔ i ∈ x') := by
    intro i h
    exact propC h (not_exists.1 hB i)
  have ha : ∃ a, ¬ (a ∈ x ↔ a ∈ y) ∧ (a ∈ x ↔ a ∈ x') := by
    by_contra hn
    apply hne
    right
    constructor
    · ext i
      exact (propA (fa i) (fb i) (not_exists.1 hn i)).1
    · ext i
      exact (propA (fa i) (fb i) (not_exists.1 hn i)).2
  have hb : ∃ b, ¬ (b ∈ x ↔ b ∈ y) ∧ ¬ (b ∈ x ↔ b ∈ x') := by
    by_contra hn
    apply hne
    left
    constructor
    · ext i
      exact (propB (fa i) (fb i) (not_exists.1 hn i)).1
    · ext i
      exact (propB (fa i) (fb i) (not_exists.1 hn i)).2
  obtain ⟨a, ha1, ha2⟩ := ha
  obtain ⟨b, hb1, hb2⟩ := hb
  have hab : a ≠ b := by
    rintro rfl
    exact hb2 ha2
  have hsub : ({a, b} : Finset (Fin k)) ⊆ (x \ y) ∪ (y \ x) := by
    intro j hj
    rw [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact mem_vary.2 ha1
    · exact mem_vary.2 hb1
  obtain ⟨D, hD1, hD2, hD3⟩ := exists_subsuperset_card_eq hsub (by rw [card_pair hab]; exact hd) hxy
  obtain ⟨A, hAdef⟩ : ∃ A : Finset (Fin k), A = D.filter (fun i => i ∈ x ↔ i ∈ x') := ⟨_, rfl⟩
  have hAD : A ⊆ D := by
    rw [hAdef]
    exact filter_subset _ _
  have hAn : A.Nonempty := ⟨a, by rw [hAdef]; exact mem_filter.2 ⟨hD1 (mem_insert_self _ _), ha2⟩⟩
  have hDAn : (D \ A).Nonempty := ⟨b, mem_sdiff.2 ⟨hD1 (mem_insert_of_mem (mem_singleton_self _)),
    fun h => by rw [hAdef] at h; exact hb2 (mem_filter.1 h).2⟩⟩
  refine le_trans (h1 D hD3 A hAD hAn hDAn) ?_
  obtain ⟨X, hX⟩ : ∃ X : Finset (Finset (Fin k)),
      X = E.filter (fun e => e ⊆ D ∧ ¬ Disjoint e A ∧ ¬ Disjoint e (D \ A)) := ⟨_, rfl⟩
  rw [← hX]
  have hsub2 : X.biUnion (fun e => e.powerset.image (fun a => (e, a))) ⊆ F := by
    intro κ hκ
    obtain ⟨e, he, hκ⟩ := mem_biUnion.1 hκ
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hκ
    rw [mem_powerset] at hc
    rw [hX] at he
    obtain ⟨heE, heD, hdA, hdDA⟩ := mem_filter.1 he
    obtain ⟨u, hue, huA⟩ := not_disjoint_iff.1 hdA
    obtain ⟨v, hve, hvA⟩ := not_disjoint_iff.1 hdDA
    have huv : u ≠ v := by
      rintro rfl
      exact (mem_sdiff.1 hvA).2 huA
    have hev : e = {u, v} := by
      symm
      apply eq_of_subset_of_card_le
      · intro j hj
        rw [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact hue
        · exact hve
      · exact le_of_eq ((hE e heE).trans (card_pair huv).symm)
    have hPk := hPe e heE c hc
    subst hev
    by_contra hnF
    have hh := hs _ hPk hnF
    dsimp only at hh
    simp only [pat hc] at hh
    have hu1 := mem_vary.1 (hD2 (heD (mem_insert_self _ _)))
    have hv1 := mem_vary.1 (hD2 (heD (mem_insert_of_mem (mem_singleton_self _))))
    rw [hAdef] at huA hvA
    have hu2 := (mem_filter.1 huA).2
    have hv2 : ¬ (v ∈ x ↔ v ∈ x') := fun h =>
      (mem_sdiff.1 hvA).2 (mem_filter.2 ⟨(mem_sdiff.1 hvA).1, h⟩)
    have hu3 : ¬ (u ∈ x' ↔ u ∈ y') := fun h => hu1 ((fb u h).1.trans (fb u h).2.symm)
    have hv3 : ¬ (v ∈ x' ↔ v ∈ y') := fun h => hv1 ((fb v h).1.trans (fb v h).2.symm)
    exact prop4 hu1 hv1 hu3 hv3 hu2 hv2 hh
  have hXdisj : (X : Set (Finset (Fin k))).PairwiseDisjoint
      (fun e => e.powerset.image (fun a => (e, a))) := by
    intro e1 _ e2 _ hne'
    refine disjoint_left.2 ?_
    intro κ h3 h4
    simp only [mem_image] at h3 h4
    obtain ⟨c1, _, rfl⟩ := h3
    obtain ⟨c2, _, h5⟩ := h4
    exact hne' (Prod.mk.inj h5).1.symm
  have hc4 : ∑ e ∈ X, (e.powerset.image (fun a => (e, a))).card = X.card * 4 := by
    apply sum_const_nat
    intro e he
    rw [hX] at he
    rw [card_image_of_injective _ (fun c1 c2 h => by simpa using h), card_powerset,
      hE e (mem_filter.1 he).1]
    rfl
  rw [Nat.mul_comm, ← hc4, ← card_biUnion hXdisj]
  exact card_le_card hsub2

theorem bwd {k d t : Nat} (hd : 2 ≤ d) {P : Finset (Finset (Fin k) × Finset (Fin k))}
    {E : Finset (Finset (Fin k))} {U : Finset (Fin k × Bool)} (hE : ∀ e ∈ E, e.card = 2)
    (hPe : ∀ e ∈ E, ∀ a, a ⊆ e → (e, a) ∈ P)
    (hPu : ∀ u ∈ U, (({u.1} : Finset (Fin k)), if u.2 then ({u.1} : Finset (Fin k)) else ∅) ∈ P)
    (h1 : ∀ D : Finset (Fin k), D.card = d → ∀ A : Finset (Fin k), A ⊆ D → A.Nonempty →
        (D \ A).Nonempty →
        t ≤ 4 * (E.filter (fun e => e ⊆ D ∧ ¬ Disjoint e A ∧ ¬ Disjoint e (D \ A))).card)
    (h2 : ∀ (i : Fin k) (D : Finset (Fin k)), i ∉ D → D.card = d → ∀ b : Bool,
        t ≤ (if (i,b) ∈ U then 1 else 0) + (E.filter (fun e => i ∈ e)).card +
          (E.filter (fun e => i ∈ e ∧ ¬ Disjoint e D)).card) :
    ∃ read : Finset (Finset (Fin k) × Finset (Fin k)) → Finset (Finset (Fin k) × Finset (Fin k)) →
        Finset (Finset (Fin k)) → Prop,
      ∀ x y : Finset (Fin k), d ≤ ((x \ y) ∪ (y \ x)).card →
        ∀ F : Finset (Finset (Fin k) × Finset (Fin k)), F ⊆ P → F.card < t →
          ∀ C : Finset (Finset (Fin k)),
            read F ((P \ F).filter (fun p => x ∩ p.1 = p.2 ∨ y ∩ p.1 = p.2)) C ↔ x ∈ C ∨ y ∈ C := by
  refine ⟨fun F Y C => ∃ x y : Finset (Fin k), d ≤ ((x \ y) ∪ (y \ x)).card ∧
      (P \ F).filter (fun p => x ∩ p.1 = p.2 ∨ y ∩ p.1 = p.2) = Y ∧ (x ∈ C ∨ y ∈ C), ?_⟩
  intro x y hxy F _ hFt C
  constructor
  · rintro ⟨x', y', hxy', hY, hC⟩
    have hs : ∀ κ ∈ P, κ ∉ F →
        ((x ∩ κ.1 = κ.2 ∨ y ∩ κ.1 = κ.2) ↔ (x' ∩ κ.1 = κ.2 ∨ y' ∩ κ.1 = κ.2)) := by
      intro κ hκ hκF
      have h3 := Finset.ext_iff.1 hY κ
      rw [mem_filter, mem_filter, mem_sdiff] at h3
      exact ⟨fun h => (h3.2 ⟨⟨hκ, hκF⟩, h⟩).2, fun h => (h3.1 ⟨⟨hκ, hκF⟩, h⟩).2⟩
    by_cases heq : (x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)
    · rcases heq with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [h3, h4] at hC
        exact hC
      · rw [h3, h4] at hC
        exact hC.symm
    · exact absurd (core hd hE hPe hPu h1 h2 hxy hxy' hs heq) (not_le.2 hFt)
  · intro h
    exact ⟨x, y, hxy, rfl, h⟩


theorem main : ∀ (k d t : Nat), 2 ≤ d → d ≤ k → 0 < t →
  let W := Finset (Fin k)
  let varying := fun (x y : W) => (x \ y) ∪ (y \ x)
  let keys := fun (E : Finset W) (U : Finset (Fin k × Bool)) =>
    (E.biUnion (fun e => e.powerset.image (fun a => (e,a)))) ∪
    U.image (fun u => (({u.1} : W), if u.2 then ({u.1} : W) else ∅))
  let works := fun (P : Finset (W × W)) =>
    ∃ read : Finset (W × W) → Finset (W × W) → Finset W → Prop,
      ∀ x y : W, d ≤ (varying x y).card →
        ∀ F : Finset (W × W), F ⊆ P → F.card < t →
          let yes := (P \ F).filter (fun p => x ∩ p.1 = p.2 ∨ y ∩ p.1 = p.2)
          ∀ C : Finset W, read F yes C ↔ x ∈ C ∨ y ∈ C
  ∀ (E : Finset W) (U : Finset (Fin k × Bool)), (∀ e ∈ E, e.card = 2) →
    (works (keys E U) ↔
      (∀ D : W, D.card = d → ∀ A : W, A ⊆ D → A.Nonempty → (D \ A).Nonempty →
        t ≤ 4 * (E.filter (fun e => e ⊆ D ∧ ¬ Disjoint e A ∧ ¬ Disjoint e (D \ A))).card) ∧
      (∀ (i : Fin k) (D : W), i ∉ D → D.card = d → ∀ b : Bool,
        t ≤ (if (i,b) ∈ U then 1 else 0) + (E.filter (fun e => i ∈ e)).card +
          (E.filter (fun e => i ∈ e ∧ ¬ Disjoint e D)).card)) := by
  intro k d t hd _ _
  dsimp only
  intro E U hE
  constructor
  · rintro ⟨read, hr⟩
    exact ⟨fun D hD A hAD hA hDA => fwd1 hr hE keys_edge keys_cases D hD A hAD hA hDA,
      fun i D hiD hD b => fwd2 hr hd keys_edge keys_unary keys_cases i D hiD hD b⟩
  · rintro ⟨h1, h2⟩
    exact bwd hd hE keys_edge keys_unary h1 h2

end PEqualNP.Outside.L_lib_2040

theorem PEqualNP.Outside.L_lib_2040 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k d t : Nat), 2 ≤ d → d ≤ k → 0 < t →
  let W := Finset (Fin k)
  let varying := fun (x y : W) => (x \ y) ∪ (y \ x)
  let keys := fun (E : Finset W) (U : Finset (Fin k × Bool)) =>
    (E.biUnion (fun e => e.powerset.image (fun a => (e,a)))) ∪
    U.image (fun u => (({u.1} : W), if u.2 then ({u.1} : W) else ∅))
  let works := fun (P : Finset (W × W)) =>
    ∃ read : Finset (W × W) → Finset (W × W) → Finset W → Prop,
      ∀ x y : W, d ≤ (varying x y).card →
        ∀ F : Finset (W × W), F ⊆ P → F.card < t →
          let yes := (P \ F).filter (fun p => x ∩ p.1 = p.2 ∨ y ∩ p.1 = p.2)
          ∀ C : Finset W, read F yes C ↔ x ∈ C ∨ y ∈ C
  ∀ (E : Finset W) (U : Finset (Fin k × Bool)), (∀ e ∈ E, e.card = 2) →
    (works (keys E U) ↔
      (∀ D : W, D.card = d → ∀ A : W, A ⊆ D → A.Nonempty → (D \ A).Nonempty →
        t ≤ 4 * (E.filter (fun e => e ⊆ D ∧ ¬ Disjoint e A ∧ ¬ Disjoint e (D \ A))).card) ∧
      (∀ (i : Fin k) (D : W), i ∉ D → D.card = d → ∀ b : Bool,
        t ≤ (if (i,b) ∈ U then 1 else 0) + (E.filter (fun e => i ∈ e)).card +
          (E.filter (fun e => i ∈ e ∧ ¬ Disjoint e D)).card)) :=
  @PEqualNP.Outside.L_lib_2040.main Classical.propDecidable
