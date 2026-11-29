import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3312_aux

theorem mem_filter' {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ (letI := inst; s.filter p) ↔ a ∈ s ∧ p a := by
  let _ := inst
  exact Finset.mem_filter

theorem mem_biUnion' {α β : Type} {inst : DecidableEq β} {s : Finset α} {t : α → Finset β} {b : β} :
    b ∈ (letI := inst; s.biUnion t) ↔ ∃ a ∈ s, b ∈ t a := by
  let _ := inst
  exact Finset.mem_biUnion

variable {m h : ℕ} {G : SimpleGraph (Fin (3*m) ⊕ Fin h)}

theorem class_ge (hG : ∀ S : Finset (Fin (3*m)), S.card ≤ 2*m ↔ ∃ (col : Fin (3*m) ⊕ Fin h → Fin 3) (a : Fin 3),
      (∀ u v, G.Adj u v → col u ≠ col v) ∧ ∀ i ∈ S, col (Sum.inl i) ≠ a)
    (col : Fin (3*m) ⊕ Fin h → Fin 3) (hcol : ∀ u v, G.Adj u v → col u ≠ col v) (z : Fin 3) :
    m ≤ (Finset.univ.filter (fun j : Fin (3*m) => col (Sum.inl j) = z)).card := by
  have h1 : (Finset.univ.filter (fun j : Fin (3*m) => ¬ col (Sum.inl j) = z)).card ≤ 2*m := by
    apply (hG _).2
    exact ⟨col, z, hcol, fun i hi => (Finset.mem_filter.1 hi).2⟩
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun j : Fin (3*m) => col (Sum.inl j) = z)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  omega

theorem class_eq (hG : ∀ S : Finset (Fin (3*m)), S.card ≤ 2*m ↔ ∃ (col : Fin (3*m) ⊕ Fin h → Fin 3) (a : Fin 3),
      (∀ u v, G.Adj u v → col u ≠ col v) ∧ ∀ i ∈ S, col (Sum.inl i) ≠ a)
    (col : Fin (3*m) ⊕ Fin h → Fin 3) (hcol : ∀ u v, G.Adj u v → col u ≠ col v) (z : Fin 3) :
    (Finset.univ.filter (fun j : Fin (3*m) => col (Sum.inl j) = z)).card = m := by
  have hz := class_ge hG col hcol z
  have hz1 := class_ge hG col hcol (z + 1)
  have hz2 := class_ge hG col hcol (z + 2)
  have n1 : ∀ w : Fin 3, w ≠ w + 1 := by decide
  have n2 : ∀ w : Fin 3, w ≠ w + 2 := by decide
  have n3 : ∀ w : Fin 3, w + 1 ≠ w + 2 := by decide
  have d01 : Disjoint (Finset.univ.filter (fun j : Fin (3*m) => col (Sum.inl j) = z))
      (Finset.univ.filter (fun j : Fin (3*m) => col (Sum.inl j) = z + 1)) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    exact n1 z (h1.symm.trans h2)
  have d02 : Disjoint (Finset.univ.filter (fun j : Fin (3*m) => col (Sum.inl j) = z))
      (Finset.univ.filter (fun j : Fin (3*m) => col (Sum.inl j) = z + 2)) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    exact n2 z (h1.symm.trans h2)
  have d12 : Disjoint (Finset.univ.filter (fun j : Fin (3*m) => col (Sum.inl j) = z + 1))
      (Finset.univ.filter (fun j : Fin (3*m) => col (Sum.inl j) = z + 2)) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    exact n3 z (h1.symm.trans h2)
  have hu := Finset.card_le_univ ((Finset.univ.filter (fun j : Fin (3*m) => col (Sum.inl j) = z) ∪
    Finset.univ.filter (fun j : Fin (3*m) => col (Sum.inl j) = z + 1)) ∪
    Finset.univ.filter (fun j : Fin (3*m) => col (Sum.inl j) = z + 2))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨d02, d12⟩),
    Finset.card_union_of_disjoint d01, Fintype.card_fin] at hu
  omega

theorem class_full (hG : ∀ S : Finset (Fin (3*m)), S.card ≤ 2*m ↔ ∃ (col : Fin (3*m) ⊕ Fin h → Fin 3) (a : Fin 3),
      (∀ u v, G.Adj u v → col u ≠ col v) ∧ ∀ i ∈ S, col (Sum.inl i) ≠ a)
    (M : Finset (Fin (3*m))) (hMc : M.card = m)
    (col : Fin (3*m) ⊕ Fin h → Fin 3) (hcol : ∀ u v, G.Adj u v → col u ≠ col v) (a : Fin 3)
    (hS : ∀ i ∈ Finset.univ \ M, col (Sum.inl i) ≠ a) :
    ∀ j ∈ M, col (Sum.inl j) = a := by
  have hsub : Finset.univ.filter (fun j : Fin (3*m) => col (Sum.inl j) = a) ⊆ M := by
    intro k hk
    by_contra hkM
    exact hS k (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hkM⟩) (Finset.mem_filter.1 hk).2
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hMc, class_eq hG col hcol a])
  intro j hj
  rw [← heq] at hj
  exact (Finset.mem_filter.1 hj).2

theorem sdiff_card (M : Finset (Fin (3*m))) (hMc : M.card = m) :
    (Finset.univ \ M).card ≤ 2*m := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hMc]
  omega

theorem no_pp (hm : 2 ≤ m) (hG : ∀ S : Finset (Fin (3*m)), S.card ≤ 2*m ↔ ∃ (col : Fin (3*m) ⊕ Fin h → Fin 3) (a : Fin 3),
      (∀ u v, G.Adj u v → col u ≠ col v) ∧ ∀ i ∈ S, col (Sum.inl i) ≠ a) (i j : Fin (3*m)) :
    ¬ G.Adj (Sum.inl i) (Sum.inl j) := by
  intro hij
  have hne : i ≠ j := by
    rintro rfl
    exact G.irrefl hij
  obtain ⟨M, hM1, -, hM3⟩ := Finset.exists_subsuperset_card_eq (n := m) (Finset.subset_univ {i, j})
    (by rw [Finset.card_pair hne]; omega) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  obtain ⟨col, a, hcol, hS⟩ := (hG (Finset.univ \ M)).1 (sdiff_card M hM3)
  have hfull := class_full hG M hM3 col hcol a hS
  have hi : col (Sum.inl i) = a := hfull i (hM1 (by simp))
  have hj : col (Sum.inl j) = a := hfull j (hM1 (by simp))
  exact hcol _ _ hij (hi.trans hj.symm)

theorem coverA (hm : 2 ≤ m) (hG : ∀ S : Finset (Fin (3*m)), S.card ≤ 2*m ↔ ∃ (col : Fin (3*m) ⊕ Fin h → Fin 3) (a : Fin 3),
      (∀ u v, G.Adj u v → col u ≠ col v) ∧ ∀ i ∈ S, col (Sum.inl i) ≠ a)
    (U T : Finset (Fin (3*m))) (hU : U.card ≤ 2*m) (hUT : Disjoint U T) (hT : T.card ≤ m)
    (hcross : ∀ x : Fin h, (∃ i ∈ U, G.Adj (Sum.inr x) (Sum.inl i)) →
      (∃ i, G.Adj (Sum.inr x) (Sum.inl i) ∧ i ∉ U) → ∃ j ∈ T, G.Adj (Sum.inr x) (Sum.inl j)) :
    ∃ I : Finset (Fin h), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj (Sum.inr x) (Sum.inr y)) ∧
      ∀ i, (∃ x ∈ I, G.Adj (Sum.inr x) (Sum.inl i)) ↔ i ∈ U := by
  classical
  obtain ⟨M, hTM, hMU, hMc⟩ := Finset.exists_subsuperset_card_eq (s := T) (t := Finset.univ \ U)
    (fun j hj => Finset.mem_sdiff.2 ⟨Finset.mem_univ _, Finset.disjoint_right.1 hUT hj⟩) hT
    (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega)
  have hMU' : ∀ j ∈ M, j ∉ U := fun j hj => (Finset.mem_sdiff.1 (hMU hj)).2
  obtain ⟨col, a, hcol, hS⟩ := (hG (Finset.univ \ M)).1 (sdiff_card M hMc)
  have hMa := class_full hG M hMc col hcol a hS
  have wit : ∀ i ∈ U, ∃ x : Fin h, G.Adj (Sum.inr x) (Sum.inl i) ∧ col (Sum.inr x) = a := by
    intro i hi
    by_contra hno
    have hno' : ∀ x : Fin h, G.Adj (Sum.inr x) (Sum.inl i) → col (Sum.inr x) ≠ a :=
      fun x hx hxa => hno ⟨x, hx, hxa⟩
    let col' : Fin (3*m) ⊕ Fin h → Fin 3 := Function.update col (Sum.inl i) a
    have hcol' : ∀ u v, G.Adj u v → col' u ≠ col' v := by
      intro u v huv
      by_cases hu : u = Sum.inl i
      · subst hu
        have hv : v ≠ Sum.inl i := fun hh => G.irrefl (hh ▸ huv)
        rcases v with v | x
        · exact absurd huv (no_pp hm hG i v)
        · simp only [col', Function.update_self, Function.update_of_ne hv]
          exact (hno' x huv.symm).symm
      · by_cases hv : v = Sum.inl i
        · subst hv
          rcases u with u | x
          · exact absurd huv (no_pp hm hG u i)
          · simp only [col', Function.update_self, Function.update_of_ne hu]
            exact hno' x huv
        · simp only [col', Function.update_of_ne hu, Function.update_of_ne hv]
          exact hcol u v huv
    have hc := class_eq hG col' hcol' a
    have hsub : insert i M ⊆ Finset.univ.filter (fun j : Fin (3*m) => col' (Sum.inl j) = a) := by
      intro j hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hjM
      · simp [col']
      · have hji : (Sum.inl j : Fin (3*m) ⊕ Fin h) ≠ Sum.inl i := by
          intro hh
          exact hMU' j hjM (Sum.inl.inj hh ▸ hi)
        simp only [col', Function.update_of_ne hji]
        exact hMa j hjM
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (fun hh => hMU' i hh hi), hMc, hc] at hle
    omega
  refine ⟨Finset.univ.filter (fun x : Fin h => col (Sum.inr x) = a ∧
    ∃ i ∈ U, G.Adj (Sum.inr x) (Sum.inl i)), ?_, ?_⟩
  · intro x hx y hy hxy
    exact hcol _ _ hxy (((Finset.mem_filter.1 hx).2.1).trans ((Finset.mem_filter.1 hy).2.1).symm)
  · intro i
    constructor
    · rintro ⟨x, hx, hxi⟩
      obtain ⟨-, hxa, hxU⟩ := Finset.mem_filter.1 hx
      by_contra hiU
      obtain ⟨j, hjT, hxj⟩ := hcross x hxU ⟨i, hxi, hiU⟩
      exact hcol _ _ hxj (hxa.trans (hMa j (hTM hjT)).symm)
    · intro hi
      obtain ⟨x, hxi, hxa⟩ := wit i hi
      exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxa, i, hi, hxi⟩, hxi⟩

theorem coverB (hm : 2 ≤ m) (hG : ∀ S : Finset (Fin (3*m)), S.card ≤ 2*m ↔ ∃ (col : Fin (3*m) ⊕ Fin h → Fin 3) (a : Fin 3),
      (∀ u v, G.Adj u v → col u ≠ col v) ∧ ∀ i ∈ S, col (Sum.inl i) ≠ a) (d : ℕ)
    (hd : ∀ (i : Fin (3*m)) (Y : Finset (Fin h)), (∀ x ∈ Y, G.Adj (Sum.inr x) (Sum.inl i)) → Y.card ≤ d)
    (U : Finset (Fin (3*m))) (hU : U.card ≤ 2*m) (hdU : d * U.card ≤ m) :
    ∃ I : Finset (Fin h), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj (Sum.inr x) (Sum.inr y)) ∧
      ∀ i, (∃ x ∈ I, G.Adj (Sum.inr x) (Sum.inl i)) ↔ i ∈ U := by
  classical
  let X := Finset.univ.filter (fun x : Fin h => (∃ i ∈ U, G.Adj (Sum.inr x) (Sum.inl i)) ∧
    ∃ i, G.Adj (Sum.inr x) (Sum.inl i) ∧ i ∉ U)
  have hpick : ∀ x ∈ X, ∃ j, G.Adj (Sum.inr x) (Sum.inl j) ∧ j ∉ U :=
    fun x hx => (Finset.mem_filter.1 hx).2.2
  choose pick hpick1 hpick2 using hpick
  have hXc : X.card ≤ d * U.card := by
    have hsub : X ⊆ U.biUnion (fun i => Finset.univ.filter
        (fun x : Fin h => G.Adj (Sum.inr x) (Sum.inl i))) := by
      intro x hx
      obtain ⟨-, ⟨i, hi, hxi⟩, -⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxi⟩⟩
    calc X.card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ i ∈ U, (Finset.univ.filter (fun x : Fin h => G.Adj (Sum.inr x) (Sum.inl i))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ U, d := Finset.sum_le_sum (fun i _ => hd i _ (fun x hx => (Finset.mem_filter.1 hx).2))
      _ = d * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  refine coverA hm hG U (X.attach.image (fun x => pick x.1 x.2)) hU ?_ ?_ ?_
  · rw [Finset.disjoint_right]
    intro j hj
    obtain ⟨⟨x, hx⟩, -, rfl⟩ := Finset.mem_image.1 hj
    exact hpick2 x hx
  · calc (X.attach.image (fun x => pick x.1 x.2)).card ≤ X.attach.card := Finset.card_image_le
      _ = X.card := Finset.card_attach
      _ ≤ d * U.card := hXc
      _ ≤ m := hdU
  · intro x hxU hxout
    have hx : x ∈ X := Finset.mem_filter.2 ⟨Finset.mem_univ _, hxU, hxout⟩
    exact ⟨pick x hx, Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, hpick1 x hx⟩

end PEqualNP.Outside.L_lib_3312_aux

open PEqualNP.Outside.L_lib_3312_aux in
theorem PEqualNP.Outside.L_lib_3312 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m h : Nat), 2 ≤ m →
  let P := Fin (3*m)
  let V := P ⊕ Fin h
  ∀ G : SimpleGraph V,
    (∀ S : Finset P, S.card ≤ 2*m ↔ ∃ (col : V → Fin 3) (a : Fin 3),
      (∀ u v, G.Adj u v → col u ≠ col v) ∧ ∀ i ∈ S, col (Sum.inl i) ≠ a) →
    let ports := fun (x : Fin h) => Finset.univ.filter (fun i : P => G.Adj (Sum.inr x) (Sum.inl i))
    let cover := fun (U : Finset P) => ∃ I : Finset (Fin h),
      (∀ x ∈ I, ∀ y ∈ I, ¬G.Adj (Sum.inr x) (Sum.inr y)) ∧ I.biUnion ports = U
    (∀ U T : Finset P, U.card ≤ 2*m → Disjoint U T → T.card ≤ m →
      (∀ x, (∃ i ∈ U, i ∈ ports x) → ¬ports x ⊆ U → ∃ j ∈ T, j ∈ ports x) → cover U) ∧
    ∀ d : Nat, (∀ i : P, (Finset.univ.filter (fun x : Fin h => i ∈ ports x)).card ≤ d) →
      ∀ U : Finset P, U.card ≤ 2*m → d*U.card ≤ m → cover U) := by
  intro m h hm P V G hG ports cover
  have hports : ∀ (x : Fin h) (i : P), i ∈ ports x ↔ G.Adj (Sum.inr x) (Sum.inl i) := fun x i =>
    mem_filter'.trans (and_iff_right (Finset.mem_univ _))
  have hcov : ∀ U : Finset P, (∃ I : Finset (Fin h), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj (Sum.inr x) (Sum.inr y)) ∧
      ∀ i, (∃ x ∈ I, G.Adj (Sum.inr x) (Sum.inl i)) ↔ i ∈ U) → cover U := by
    rintro U ⟨I, hI1, hI2⟩
    refine ⟨I, hI1, ?_⟩
    ext i
    rw [mem_biUnion', ← hI2 i]
    constructor
    · rintro ⟨x, hx, hix⟩
      exact ⟨x, hx, (hports x i).1 hix⟩
    · rintro ⟨x, hx, hix⟩
      exact ⟨x, hx, (hports x i).2 hix⟩
  refine ⟨?_, ?_⟩
  · intro U T hU hUT hT hcross
    apply hcov
    apply coverA hm hG U T hU hUT hT
    intro x hxU hxout
    obtain ⟨j, hjT, hj⟩ := hcross x (by
      obtain ⟨i, hi, hxi⟩ := hxU
      exact ⟨i, hi, (hports x i).2 hxi⟩) (by
      obtain ⟨i, hxi, hiU⟩ := hxout
      intro hsub
      exact hiU (hsub ((hports x i).2 hxi)))
    exact ⟨j, hjT, (hports x j).1 hj⟩
  · intro d hd U hU hdU
    apply hcov
    refine coverB hm hG d ?_ U hU hdU
    intro i Y hY
    refine le_trans (Finset.card_le_card ?_) (hd i)
    intro x hx
    exact mem_filter'.2 ⟨Finset.mem_univ _, (hports x i).2 (hY x hx)⟩
