import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Combinatorics.Hall.Basic

namespace PEqualNP.Outside.L_lib_3318

private def monochromatic {q s : Nat} (f : Fin q → Fin s → Fin q)
    (x : Fin q → Fin s) : Prop :=
  ∃ a, ∀ i, f i (x i) = a

private def hasBoxes {q s : Nat} (D : Finset (Fin q → Fin s)) : Prop :=
  ∃ k : Nat, k ≤ q ∧ ∃ B : Fin k → Fin q → Finset (Fin s),
    (∀ j i, (B j i).Nonempty) ∧
    (∀ j l, j ≠ l → ∀ i, Disjoint (B j i) (B l i)) ∧
    (∀ x : Fin q → Fin s, x ∈ D ↔ ∃ j, ∀ i, x i ∈ B j i) ∧
    (k = q → ∀ i, ∀ u : Fin s, ∃ j, u ∈ B j i) ∧
    (k + 1 = q → ∃ i, ∀ u : Fin s, ∃ j, u ∈ B j i)

private theorem clique_extends {q : Nat} (f : Fin q → Fin q) :
    (∃ g : Fin q → Fin q, Function.Injective g ∧ ∀ i, g i ≠ f i) ↔
      ¬ (∃ a, ∀ i, f i = a) := by
  classical
  constructor
  · rintro ⟨g, hgi, hgf⟩ ⟨a, ha⟩
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective hgi a
    exact hgf i (hi.trans (ha i).symm)
  · intro hf
    let r := fun i a => a ≠ f i
    apply (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp
    intro S
    suffices hN : ∀ N : Finset (Fin q),
        (∀ a, a ∈ N ↔ ∃ i ∈ S, r i a) → S.card ≤ N.card by
      exact hN _ (fun a => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    intro N hNmem
    by_cases hS : S = Finset.univ
    · have hN : N = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro a
        have : ∃ i, a ≠ f i := by
          by_contra! h
          exact hf ⟨a, fun i => (h i).symm⟩
        obtain ⟨i, hi⟩ := this
        exact (hNmem a).mpr ⟨i, hS.symm ▸ Finset.mem_univ i, hi⟩
      rw [hS, hN]
    · obtain rfl | ⟨i, hi⟩ := S.eq_empty_or_nonempty
      · simp
      have hcard : S.card < q := by
        simpa using Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hS⟩)
      have hsubset : Finset.univ.erase (f i) ⊆ N := by
        intro a ha
        exact (hNmem a).mpr ⟨i, hi, (Finset.mem_erase.mp ha).1⟩
      have hle := Finset.card_le_card hsubset
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin] at hle
      omega

private theorem boxes_of_colours {q s : Nat} {D : Finset (Fin q → Fin s)}
    (f : Fin q → Fin s → Fin q) (hm : ∀ x, x ∈ D ↔ monochromatic f x) :
    hasBoxes D := by
  classical
  let C : Finset (Fin q) := Finset.univ.filter (fun a => ∀ i, ∃ u, f i u = a)
  have hC (a : Fin q) : a ∈ C ↔ ∀ i, ∃ u, f i u = a := by
    simp [C]
  let e := C.equivFin.symm
  let B : Fin C.card → Fin q → Finset (Fin s) :=
    fun j i => Finset.univ.filter (fun u => f i u = (e j).val)
  have hB (j i u) : u ∈ B j i ↔ f i u = (e j).val := by
    simp [B]
  have hlabel {a : Fin q} (ha : a ∈ C) (i : Fin q) (u : Fin s)
      (hu : f i u = a) : ∃ j, u ∈ B j i := by
    obtain ⟨j, hj⟩ := e.surjective ⟨a, ha⟩
    exact ⟨j, (hB j i u).mpr (hu.trans (congrArg Subtype.val hj).symm)⟩
  have hsub : C ⊆ Finset.univ := Finset.subset_univ C
  refine ⟨C.card, ?_, B, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using Finset.card_le_card hsub
  · intro j i
    obtain ⟨u, hu⟩ := (hC _).mp (e j).property i
    exact ⟨u, (hB j i u).mpr hu⟩
  · intro j l hjl i
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact hjl (e.injective (Subtype.ext ((hB j i u).mp hu |>.symm.trans
      ((hB l i u).mp hv))))
  · intro x
    rw [hm]
    constructor
    · rintro ⟨a, ha⟩
      have hac : a ∈ C := (hC a).mpr (fun i => ⟨x i, ha i⟩)
      obtain ⟨j, hj⟩ := e.surjective ⟨a, hac⟩
      exact ⟨j, fun i => (hB j i (x i)).mpr
        ((ha i).trans (congrArg Subtype.val hj).symm)⟩
    · rintro ⟨j, hj⟩
      exact ⟨(e j).val, fun i => (hB j i (x i)).mp (hj i)⟩
  · intro hk i u
    have hfull : C = Finset.univ :=
      Finset.eq_of_subset_of_card_le hsub (by simp [hk])
    exact hlabel (by rw [hfull]; exact Finset.mem_univ _) i u rfl
  · intro hk
    let E : Finset (Fin q) := Finset.univ \ C
    have hE : E.card = 1 := by
      have hcard := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at hcard
      change E.card + C.card = q at hcard
      omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hE
    have ham : a ∈ E := by rw [ha]; exact Finset.mem_singleton_self _
    have hnot := (Finset.mem_sdiff.mp ham).2
    have habs : ∃ i, ∀ u, f i u ≠ a := by
      by_contra! h
      exact hnot ((hC a).mpr h)
    obtain ⟨i, hi⟩ := habs
    refine ⟨i, fun u => hlabel ?_ i u rfl⟩
    by_contra hu
    have hum : f i u ∈ E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩
    rw [ha, Finset.mem_singleton] at hum
    exact hi u hum

private theorem colours_of_boxes {q s : Nat} {D : Finset (Fin q → Fin s)}
    (hq : 3 ≤ q) (hboxes : hasBoxes D) :
    ∃ f : Fin q → Fin s → Fin q, ∀ x, x ∈ D ↔ monochromatic f x := by
  classical
  obtain ⟨k, hk, B, _, hdisj, hD, hfull, hone⟩ := hboxes
  let first : Fin q := ⟨0, by omega⟩
  let second : Fin q := ⟨1, by omega⟩
  have hsecond : second ≠ first := by
    intro he
    have : (1 : Nat) = 0 := congrArg Fin.val he
    omega
  let boxColour : Fin k → Fin q := fun j => j.castLE hk
  let spare (i : Fin q) : Fin q :=
    if h : k + 1 < q ∧ i = first then ⟨k + 1, h.1⟩
    else if h : k < q then ⟨k, h⟩ else first
  let f (i : Fin q) (u : Fin s) : Fin q :=
    if h : ∃ j, u ∈ B j i then boxColour (Classical.choose h) else spare i
  have hspare (i : Fin q) (hlt : k < q) : k ≤ (spare i).val := by
    by_cases h : k + 1 < q ∧ i = first
    · rw [show spare i = ⟨k + 1, h.1⟩ from dif_pos h]
      exact Nat.le_succ k
    · have heq : spare i = ⟨k, hlt⟩ := by
        dsimp only [spare]
        rw [dif_neg h, dif_pos hlt]
      rw [heq]
  have hcolour (i : Fin q) (u : Fin s) (j : Fin k) :
      u ∈ B j i → f i u = boxColour j := by
    intro hu
    have he : ∃ l, u ∈ B l i := ⟨j, hu⟩
    have hj : Classical.choose he = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj _ _ hne i) (Classical.choose_spec he) hu
    dsimp only [f]
    rw [dif_pos he, hj]
  refine ⟨f, fun x => (hD x).trans ?_⟩
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨boxColour j, fun i => hcolour i (x i) j (hj i)⟩
  · rintro ⟨a, ha⟩
    by_cases hlt : a.val < k
    · let j : Fin k := ⟨a.val, hlt⟩
      have hj : boxColour j = a := Fin.ext rfl
      refine ⟨j, fun i => ?_⟩
      by_cases he : ∃ l, x i ∈ B l i
      · obtain ⟨l, hl⟩ := he
        have hcl : boxColour l = boxColour j :=
          (hcolour i (x i) l hl).symm.trans ((ha i).trans hj.symm)
        have hlj : l = j := Fin.ext (congrArg (fun a : Fin q => a.val) hcl)
        exact hlj ▸ hl
      · have hkq : k < q := by
          by_contra! hnk
          exact he (hfull (le_antisymm hk hnk) i (x i))
        have hfa : spare i = a := (dif_neg he).symm.trans (ha i)
        have hle := hspare i hkq
        rw [hfa] at hle
        omega
    · have hn (i : Fin q) : ¬ ∃ j, x i ∈ B j i := by
        rintro ⟨j, hj⟩
        have hval : a.val = j.val :=
          congrArg Fin.val ((ha i).symm.trans (hcolour i (x i) j hj))
        exact hlt (hval ▸ j.isLt)
      have hkq : k < q := lt_of_le_of_lt (Nat.le_of_not_gt hlt) a.isLt
      by_cases hkone : k + 1 = q
      · obtain ⟨i, hi⟩ := hone hkone
        exact (hn i (hi (x i))).elim
      · have htwo : k + 1 < q := by omega
        have hfst : spare first = ⟨k + 1, htwo⟩ := dif_pos ⟨htwo, rfl⟩
        have hsnd : spare second = ⟨k, hkq⟩ := by
          dsimp only [spare]
          rw [dif_neg (fun h : k + 1 < q ∧ second = first => hsecond h.2), dif_pos hkq]
        have hfa (i : Fin q) : spare i = a := (dif_neg (hn i)).symm.trans (ha i)
        have heq := congrArg Fin.val ((hfa first).trans (hfa second).symm)
        rw [hfst, hsnd] at heq
        simp at heq

private theorem realizes_with_anchors {q s : Nat} {D : Finset (Fin q → Fin s)}
    (f : Fin q → Fin s → Fin q) (hm : ∀ x, x ∈ D ↔ monochromatic f x) :
    ∃ H : SimpleGraph ((Fin q × Fin s) ⊕ Fin q), ∀ F : Finset (Fin q → Fin s),
      (∃ c : ((Fin q × Fin s) ⊕ Fin q) → Fin q,
        (∀ v w, H.Adj v w → c v ≠ c w) ∧
        ∀ y ∈ F, ∃ g : Fin q → Fin q, Function.Injective g ∧
          ∀ i, g i ≠ c (Sum.inl (i, y i))) ↔ Disjoint F D := by
  let base : ((Fin q × Fin s) ⊕ Fin q) → Fin q :=
    Sum.elim (fun p => f p.1 p.2) id
  let H : SimpleGraph ((Fin q × Fin s) ⊕ Fin q) :=
    { Adj := fun v w => base v ≠ base w
      symm := ⟨fun _ _ h => Ne.symm h⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  refine ⟨H, fun F => ?_⟩
  constructor
  · rintro ⟨c, hc, htest⟩
    let label : Fin q → Fin q := fun i => c (Sum.inr i)
    have hlabel : Function.Injective label := by
      intro a b hab
      by_contra hne
      exact hc (Sum.inr a) (Sum.inr b) hne hab
    have hpin (v) : c v = label (base v) := by
      obtain ⟨i, hi⟩ := Finite.surjective_of_injective hlabel (c v)
      have hiv : i = base v := by
        by_contra hne
        exact hc (Sum.inr i) v hne hi
      exact hi.symm.trans (congrArg label hiv)
    apply Finset.disjoint_left.mpr
    intro y hyF hyD
    obtain ⟨a, ha⟩ := (hm y).mp hyD
    apply (clique_extends (fun i => c (Sum.inl (i, y i)))).mp (htest y hyF)
    exact ⟨label a, fun i =>
      (hpin (Sum.inl (i, y i))).trans (congrArg label (ha i))⟩
  · intro h
    refine ⟨base, fun _ _ hvw => hvw, fun y hy => ?_⟩
    apply (clique_extends (fun i => f i (y i))).mpr
    exact fun hmono => Finset.disjoint_left.mp h hy ((hm y).mpr hmono)

end PEqualNP.Outside.L_lib_3318

theorem PEqualNP.Outside.L_lib_3318 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q s : Nat, 3 ≤ q → 1 ≤ s →
  let T := Fin q × Fin s
  let A := Fin q → Fin s
  let accepts := fun (t : Nat) (H : SimpleGraph (T ⊕ Fin t)) (F : Finset A) =>
    ∃ c : (T ⊕ Fin t) → Fin q,
      (∀ v w, H.Adj v w → c v ≠ c w) ∧
      ∀ y ∈ F, ∃ g : Fin q → Fin q, Function.Injective g ∧
        ∀ i, g i ≠ c (Sum.inl (i, y i))
  ∀ D : Finset A,
    (∃ t : Nat, ∃ H : SimpleGraph (T ⊕ Fin t),
      ∀ F : Finset A, accepts t H F ↔ Disjoint F D) ↔
    ∃ k : Nat, k ≤ q ∧ ∃ B : Fin k → Fin q → Finset (Fin s),
      (∀ j i, (B j i).Nonempty) ∧
      (∀ j l, j ≠ l → ∀ i, Disjoint (B j i) (B l i)) ∧
      (∀ x : A, x ∈ D ↔ ∃ j, ∀ i, x i ∈ B j i) ∧
      (k = q → ∀ i, ∀ u : Fin s, ∃ j, u ∈ B j i) ∧
      (k + 1 = q → ∃ i, ∀ u : Fin s, ∃ j, u ∈ B j i) := by
  classical
  intro q s hq hs
  dsimp only
  intro D
  change _ ↔ PEqualNP.Outside.L_lib_3318.hasBoxes D
  constructor
  · rintro ⟨t, H, hH⟩
    have hdisj : Disjoint (Finset.univ \ D) D := Finset.sdiff_disjoint
    obtain ⟨c, hc, htest⟩ := (hH _).mpr hdisj
    let f (i : Fin q) (u : Fin s) := c (Sum.inl (i, u))
    apply PEqualNP.Outside.L_lib_3318.boxes_of_colours f
    intro x
    constructor
    · intro hx
      by_contra hn
      have hg := (PEqualNP.Outside.L_lib_3318.clique_extends
        (fun i => f i (x i))).mpr hn
      have hd := (hH {x}).mp ⟨c, hc, fun y hy => by
        have hyx : y = x := Finset.mem_singleton.mp hy
        subst y
        exact hg⟩
      exact Finset.disjoint_left.mp hd (Finset.mem_singleton_self x) hx
    · intro hm
      by_contra hx
      have hmem : x ∈ Finset.univ \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      exact (PEqualNP.Outside.L_lib_3318.clique_extends
        (fun i => f i (x i))).mp (htest x hmem) hm
  · intro h
    obtain ⟨f, hf⟩ := PEqualNP.Outside.L_lib_3318.colours_of_boxes hq h
    obtain ⟨H, hH⟩ := PEqualNP.Outside.L_lib_3318.realizes_with_anchors f hf
    exact ⟨q, H, hH⟩
