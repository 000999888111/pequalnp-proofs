import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Image
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace PEqualNP.Outside.L_pcx_731

open scoped BigOperators

private abbrev Edge (n : ℕ) := Fin n × Fin n

-- Differences of matchings have zero sum along every row and column.
private def balance {n : ℕ} (W : Finset (Edge n)) :
    Submodule ℚ (Edge n → ℚ) := by
  refine
    { carrier := {f | (∀ e ∉ W, f e = 0) ∧
        (∀ r, ∑ s, f (r, s) = 0) ∧ (∀ s, ∑ r, f (r, s) = 0)}, add_mem' := ?_,
      zero_mem' := ?_, smul_mem' := ?_ }
  · intro f g hf hg
    rcases hf with ⟨hf, hfr, hfc⟩
    rcases hg with ⟨hg, hgr, hgc⟩
    refine ⟨fun e he => ?_, fun r => ?_, fun s => ?_⟩
    · change f e + g e = 0
      rw [hf e he, hg e he, add_zero]
    · change ∑ s, (f (r, s) + g (r, s)) = 0
      rw [Finset.sum_add_distrib, hfr r, hgr r, add_zero]
    · change ∑ r, (f (r, s) + g (r, s)) = 0
      rw [Finset.sum_add_distrib, hfc s, hgc s, add_zero]
  · change (∀ e ∉ W, (0 : ℚ) = 0) ∧
      (∀ r : Fin n, ∑ _s : Fin n, (0 : ℚ) = 0) ∧
      (∀ s : Fin n, ∑ _r : Fin n, (0 : ℚ) = 0)
    simp
  · intro c f hf
    rcases hf with ⟨hf, hfr, hfc⟩
    refine ⟨fun e he => ?_, fun r => ?_, fun s => ?_⟩
    · change c * f e = 0
      rw [hf e he, mul_zero]
    · change ∑ s, c * f (r, s) = 0
      rw [← Finset.mul_sum, hfr r, mul_zero]
    · change ∑ r, c * f (r, s) = 0
      rw [← Finset.mul_sum, hfc s, mul_zero]

private def restrictEdges {α : Type*} (S : Finset α) : (α → ℚ) →ₗ[ℚ] (S → ℚ) where
  toFun f e := f e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def sumEdges {α : Type*} (S : Finset α) : (α → ℚ) →ₗ[ℚ] ℚ where
  toFun f := ∑ e ∈ S, f e
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' c f := by
    change (∑ e ∈ S, c * f e) = c * ∑ e ∈ S, f e
    rw [Finset.mul_sum]

private def markBalance {n : ℕ} (W A B : Finset (Edge n)) : Submodule ℚ (balance W) :=
  ((sumEdges A).comp (balance W).subtype).ker ⊓
    ((sumEdges B).comp (balance W).subtype).ker

private lemma image_card_bound {α β : Type*} [DecidableEq β]
    (Z : Finset α) (f : α → β)
    (h : ∀ e ∈ Z, ∃ d ∈ Z, f d = f e ∧ d ≠ e) :
    2 * (Z.image f).card ≤ Z.card := by
  calc
    2 * (Z.image f).card = ∑ _b ∈ Z.image f, (2 : ℕ) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.mul_comm] <;> rfl
    _ ≤ ∑ b ∈ Z.image f, (Z.filter (fun e => f e = b)).card := by
      apply Finset.sum_le_sum
      intro b hb
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨d, hd, hde, hne⟩ := h e he
      exact Finset.one_lt_card_iff.mpr
        ⟨d, e, Finset.mem_filter.mpr ⟨hd, hde⟩, Finset.mem_filter.mpr ⟨he, rfl⟩, hne⟩
    _ = Z.card := (Finset.card_eq_sum_card_image f Z).symm

private lemma another_nonzero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℚ) (h : ∑ i, f i = 0) (i : ι) (hi : f i ≠ 0) :
    ∃ j, j ≠ i ∧ f j ≠ 0 := by
  by_contra! hz
  exact hi ((Finset.sum_eq_single i (fun j _ hj => hz j hj) (by simp)).symm.trans h)

private lemma flow_vanishes {n : ℕ} {W K : Finset (Edge n)}
    (forest : ∀ Z : Finset (Edge n), Z ⊆ W \ K → Z.Nonempty →
      Z.card < (Z.image Prod.fst).card + (Z.image Prod.snd).card)
    (v : balance W) (hK : ∀ e ∈ K, v.val e = 0) : v = 0 := by
  classical
  -- Every row and column meeting the support must contain at least two support cells.
  let Z := Finset.univ.filter (fun e => v.val e ≠ 0)
  have memZ (e : Edge n) : e ∈ Z ↔ v.val e ≠ 0 := by simp [Z]
  obtain ⟨hW, hr, hs⟩ := v.property
  have hZ : Z ⊆ W \ K := by
    intro e he
    have hne := (memZ e).mp he
    exact Finset.mem_sdiff.mpr ⟨by_contra (fun hn => hne (hW e hn)),
      fun hk => hne (hK e hk)⟩
  have hrow : 2 * (Z.image Prod.fst).card ≤ Z.card := by
    apply image_card_bound
    rintro ⟨r, s⟩ he
    obtain ⟨t, hts, ht⟩ := another_nonzero (fun t => v.val (r, t))
      (hr r) s ((memZ (r, s)).mp he)
    exact ⟨(r, t), (memZ (r, t)).mpr ht, rfl, fun h => hts (congrArg Prod.snd h)⟩
  have hcol : 2 * (Z.image Prod.snd).card ≤ Z.card := by
    apply image_card_bound
    rintro ⟨r, s⟩ he
    obtain ⟨t, htr, ht⟩ := another_nonzero (fun t => v.val (t, s))
      (hs s) r ((memZ (r, s)).mp he)
    exact ⟨(t, s), (memZ (t, s)).mpr ht, rfl, fun h => htr (congrArg Prod.fst h)⟩
  apply Subtype.ext
  funext e
  change v.val e = 0
  by_contra hne
  have hlt := forest Z hZ ⟨e, (memZ e).mpr hne⟩
  omega

private def matchingCells {n : ℕ} (a : Equiv.Perm (Fin n)) : Finset (Edge n) :=
  Finset.univ.image (fun r : Fin n => (r, a r))

private lemma mem_matchingCells {n : ℕ} (a : Equiv.Perm (Fin n)) {e : Edge n} :
    e ∈ matchingCells a ↔ a e.1 = e.2 := by
  rcases e with ⟨r, s⟩
  constructor
  · intro he
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp he
    rcases Prod.mk.inj ht with ⟨rfl, h⟩
    exact h
  · intro h
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, congrArg (Prod.mk r) h⟩

private def incidence {n : ℕ} (a : Equiv.Perm (Fin n)) (e : Edge n) : ℚ :=
  if e ∈ matchingCells a then 1 else 0

private lemma incidence_sum_row {n : ℕ} (a : Equiv.Perm (Fin n)) (r : Fin n) :
    ∑ s, incidence a (r, s) = 1 := by
  rw [Finset.sum_eq_single_of_mem (a r) (Finset.mem_univ _) (fun s _ hs => ?_)]
  · simp [incidence, mem_matchingCells]
  · simp [incidence, mem_matchingCells, Ne.symm hs]

private lemma incidence_sum_col {n : ℕ} (a : Equiv.Perm (Fin n)) (s : Fin n) :
    ∑ r, incidence a (r, s) = 1 := by
  rw [Finset.sum_eq_single_of_mem (a.symm s) (Finset.mem_univ _) (fun r _ hr => ?_)]
  · simp [incidence, mem_matchingCells]
  · have h : a r ≠ s := fun he => hr (a.injective (he.trans (a.apply_symm_apply s).symm))
    simp [incidence, mem_matchingCells, h]

private lemma incidence_sum_marks {n : ℕ} (a : Equiv.Perm (Fin n)) (D : Finset (Edge n)) :
    ∑ e ∈ D, incidence a e = ((matchingCells a ∩ D).card : ℚ) := by
  change (∑ e ∈ D, if e ∈ matchingCells a then (1 : ℚ) else 0) = _
  rw [← Finset.sum_filter]
  have h : D.filter (fun e => e ∈ matchingCells a) = matchingCells a ∩ D := by
    ext e
    simp [and_comm]
  rw [h]
  simp

private lemma incidence_on_marks {n : ℕ} {a : Equiv.Perm (Fin n)} {D : Finset (Edge n)}
    {e x : Edge n} (h : matchingCells a ∩ D = {x}) (he : e ∈ D) :
    incidence a e = if e = x then 1 else 0 := by
  have hm : e ∈ matchingCells a ↔ e = x := by
    rw [← Finset.mem_singleton, ← h, Finset.mem_inter, and_iff_left he]
  simp only [incidence, hm]

private def matchingDifference {n : ℕ} {W : Finset (Edge n)} {a b : Equiv.Perm (Fin n)}
    (ha : matchingCells a ⊆ W) (hb : matchingCells b ⊆ W) : balance W :=
  ⟨fun e => incidence a e - incidence b e, by
    refine ⟨fun e he => ?_, fun r => ?_, fun s => ?_⟩
    · have hna : e ∉ matchingCells a := fun h => he (ha h)
      have hnb : e ∉ matchingCells b := fun h => he (hb h)
      simp [incidence, hna, hnb]
    · rw [Finset.sum_sub_distrib, incidence_sum_row, incidence_sum_row, sub_self]
    · rw [Finset.sum_sub_distrib, incidence_sum_col, incidence_sum_col, sub_self]⟩

private lemma sum_matchingDifference {n : ℕ} {W : Finset (Edge n)} {a b : Equiv.Perm (Fin n)}
    (ha : matchingCells a ⊆ W) (hb : matchingCells b ⊆ W) (D : Finset (Edge n)) :
    ∑ e ∈ D, (matchingDifference ha hb).val e =
      ((matchingCells a ∩ D).card : ℚ) - ((matchingCells b ∩ D).card : ℚ) := by
  change (∑ e ∈ D, (incidence a e - incidence b e)) = _
  rw [Finset.sum_sub_distrib, incidence_sum_marks, incidence_sum_marks]

private lemma onto_of_unit_vectors {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid V] [Module ℚ V] (f : V →ₗ[ℚ] (ι → ℚ))
    (h : ∀ i, ∃ v, ∀ j, f v j = if j = i then 1 else 0) :
    Function.Surjective f := by
  classical
  choose v hv using h
  intro w
  refine ⟨∑ i, w i • v i, ?_⟩
  funext j
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [map_smul]
    change w j * f (v j) j = w j
    simp [hv]
  · intro i _ hi
    rw [map_smul]
    change w i * f (v i) j = 0
    simp [hv, Ne.symm hi]

private lemma all_mark_counts {p q n : ℕ} (hp : 0 < p) (hq : 0 < q)
    (L : Fin p → Edge n) (R : Fin q → Edge n) (W K : Finset (Edge n))
    (hL : Function.Injective L) (hR : Function.Injective R) :
    let DL := Finset.univ.image L
    let DR := Finset.univ.image R
    Disjoint DL DR → K.card ≤ p + q - 2 →
    (∀ Z : Finset (Edge n), Z ⊆ W \ K → Z.Nonempty →
      Z.card < (Z.image Prod.fst).card + (Z.image Prod.snd).card) →
    (∀ i j, ∃ a : Equiv.Perm (Fin n), matchingCells a ⊆ W ∧
      matchingCells a ∩ DL = {L i} ∧ matchingCells a ∩ DR = {R j}) →
    ∀ b : Equiv.Perm (Fin n), matchingCells b ⊆ W →
      (matchingCells b ∩ DL).card = 1 ∧ (matchingCells b ∩ DR).card = 1 := by
  classical
  intro DL DR hdisj hK forest pairs
  let i₀ : Fin p := ⟨0, hp⟩
  let j₀ : Fin q := ⟨0, hq⟩
  choose a ha hleft hright using pairs
  have memL (i : Fin p) : L i ∈ DL := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have memR (j : Fin q) : R j ∈ DR := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let C := DL.erase (L i₀) ∪ DR.erase (R j₀)
  have hC : C.card = p + q - 2 := by
    have hdisj' : Disjoint (DL.erase (L i₀)) (DR.erase (R j₀)) :=
      hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
    change (DL.erase (L i₀) ∪ DR.erase (R j₀)).card = _
    rw [Finset.card_union_of_disjoint hdisj', Finset.card_erase_of_mem (memL i₀),
      Finset.card_erase_of_mem (memR j₀)]
    dsimp only [DL, DR]
    rw [Finset.card_image_of_injective _ hL, Finset.card_image_of_injective _ hR]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  let G := markBalance W DL DR
  let f : G →ₗ[ℚ] (C → ℚ) :=
    (restrictEdges C).comp ((balance W).subtype.comp G.subtype)
  have goodDiff (i : Fin p) (j : Fin q) :
      ∃ v : G, ∀ e, v.val.val e = incidence (a i j) e - incidence (a i₀ j₀) e := by
    let v := matchingDifference (ha i j) (ha i₀ j₀)
    have hv : v ∈ G := by
      change (∑ e ∈ DL, v.val e) = 0 ∧ (∑ e ∈ DR, v.val e) = 0
      constructor
      · rw [sum_matchingDifference, hleft i j, hleft i₀ j₀, Finset.card_singleton,
          Finset.card_singleton, sub_self]
      · rw [sum_matchingDifference, hright i j, hright i₀ j₀, Finset.card_singleton,
          Finset.card_singleton, sub_self]
    exact ⟨⟨v, hv⟩, fun _ => rfl⟩
  have left_ne_right {e : Edge n} (he : e ∈ DL) (j : Fin q) : e ≠ R j := by
    intro h
    exact Finset.disjoint_left.mp hdisj (h ▸ he) (memR j)
  have right_ne_left {e : Edge n} (he : e ∈ DR) (i : Fin p) : e ≠ L i := by
    intro h
    exact Finset.disjoint_left.mp hdisj (memL i) (h ▸ he)
  have noLeftBase (e : C) : e.val ≠ L i₀ := by
    rcases Finset.mem_union.mp e.property with h | h
    · exact (Finset.mem_erase.mp h).1
    · exact right_ne_left (Finset.mem_erase.mp h).2 i₀
  have noRightBase (e : C) : e.val ≠ R j₀ := by
    rcases Finset.mem_union.mp e.property with h | h
    · exact left_ne_right (Finset.mem_erase.mp h).2 j₀
    · exact (Finset.mem_erase.mp h).1
  have coordinates (i : Fin p) (j : Fin q) (e : C) :
      incidence (a i j) e.val - incidence (a i₀ j₀) e.val =
        (if e.val = L i then 1 else 0) + (if e.val = R j then 1 else 0) := by
    rcases Finset.mem_union.mp e.property with h | h
    · have he := (Finset.mem_erase.mp h).2
      rw [incidence_on_marks (hleft i j) he, incidence_on_marks (hleft i₀ j₀) he,
        if_neg (noLeftBase e), if_neg (left_ne_right he j), sub_zero, add_zero]
    · have he := (Finset.mem_erase.mp h).2
      rw [incidence_on_marks (hright i j) he, incidence_on_marks (hright i₀ j₀) he,
        if_neg (noRightBase e), if_neg (right_ne_left he i), sub_zero, zero_add]
  have hf : Function.Surjective f := by
    refine onto_of_unit_vectors (ι := C) (V := G) f ?_
    intro e
    rcases Finset.mem_union.mp e.property with h | h
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_erase.mp h).2
      obtain ⟨v, hv⟩ := goodDiff i j₀
      refine ⟨v, fun d => ?_⟩
      change v.val.val d.val = _
      rw [hv, coordinates, if_neg (noRightBase d), add_zero, hi]
      simp only [Subtype.val_inj]
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_erase.mp h).2
      obtain ⟨v, hv⟩ := goodDiff i₀ j
      refine ⟨v, fun d => ?_⟩
      change v.val.val d.val = _
      rw [hv, coordinates, if_neg (noLeftBase d), zero_add, hj]
      simp only [Subtype.val_inj]
  -- The marked coordinates already account for the entire dimension allowed by K.
  let g := (restrictEdges K).comp (balance W).subtype
  have hg : Function.Injective g := by
    intro v w h
    apply sub_eq_zero.mp
    apply flow_vanishes forest
    intro e he
    change v.val e - w.val e = 0
    exact sub_eq_zero.mpr (congrFun h ⟨e, he⟩)
  have hupper := LinearMap.finrank_le_finrank_of_injective hg
  have hlower := LinearMap.finrank_le_finrank_of_surjective hf
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hupper hlower
  have hfull : G = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    refine le_antisymm (Submodule.finrank_le _) ?_
    calc
      Module.finrank ℚ (balance W) ≤ K.card := hupper
      _ ≤ p + q - 2 := hK
      _ = C.card := hC.symm
      _ ≤ Module.finrank ℚ G := hlower
  intro b hb
  let v := matchingDifference hb (ha i₀ j₀)
  have hv : v ∈ G := by
    rw [hfull]
    exact Submodule.mem_top
  change (∑ e ∈ DL, v.val e) = 0 ∧ (∑ e ∈ DR, v.val e) = 0 at hv
  obtain ⟨hvl, hvr⟩ := hv
  rw [sum_matchingDifference, hleft i₀ j₀, Finset.card_singleton, sub_eq_zero] at hvl
  rw [sum_matchingDifference, hright i₀ j₀, Finset.card_singleton, sub_eq_zero] at hvr
  exact ⟨Nat.cast_injective hvl, Nat.cast_injective hvr⟩

private def queryHit {p q n : ℕ} (L : Fin p → Edge n) (R : Fin q → Edge n)
    (F H : Finset (Edge n)) (X : Finset (Fin p)) (Y : Finset (Fin q)) : Prop :=
  ∃ a : Equiv.Perm (Fin n), matchingCells a ⊆ (F ∪ (X.image L ∪ Y.image R)) ∩ H

private lemma from_marked_side {α : Type*} [DecidableEq α] {F A B A' B' : Finset α}
    (hF : Disjoint F A) (hAB : Disjoint A B) (hB' : B' ⊆ B)
    {e : α} (he : e ∈ A) (hm : e ∈ F ∪ (A' ∪ B')) : e ∈ A' := by
  rcases Finset.mem_union.mp hm with h | h
  · exact (Finset.disjoint_left.mp hF h he).elim
  · rcases Finset.mem_union.mp h with h | h
    · exact h
    · exact (Finset.disjoint_left.mp hAB he (hB' h)).elim

private lemma hit_pairs {p q n : ℕ} (L : Fin p → Edge n) (R : Fin q → Edge n)
    (F : Finset (Edge n)) :
    let DL := Finset.univ.image L
    let DR := Finset.univ.image R
    Disjoint DL DR → Disjoint F (DL ∪ DR) →
    (∀ a : Equiv.Perm (Fin n), matchingCells a ⊆ F ∪ (DL ∪ DR) →
      (matchingCells a ∩ DL).card = 1 ∧ (matchingCells a ∩ DR).card = 1) →
    ∀ (H S : Finset (Edge n)), S ⊆ DR →
      ∀ (X : Finset (Fin p)) (Y : Finset (Fin q)),
        queryHit L R F (H \ S) X Y ↔
          ∃ i ∈ X, ∃ j ∈ Y, queryHit L R F H {i} {j} ∧ R j ∉ S := by
  intro DL DR hLR hF counts H S hS X Y
  have subL (X' : Finset (Fin p)) : X'.image L ⊆ DL :=
    Finset.image_subset_image (Finset.subset_univ _)
  have subR (Y' : Finset (Fin q)) : Y'.image R ⊆ DR :=
    Finset.image_subset_image (Finset.subset_univ _)
  have onlyL {X' : Finset (Fin p)} {Y' : Finset (Fin q)} {e : Edge n}
      (he : e ∈ DL) (hm : e ∈ F ∪ (X'.image L ∪ Y'.image R)) : e ∈ X'.image L :=
    from_marked_side (hF.mono_right (Finset.subset_union_left)) hLR (subR Y') he hm
  have onlyR {X' : Finset (Fin p)} {Y' : Finset (Fin q)} {e : Edge n}
      (he : e ∈ DR) (hm : e ∈ F ∪ (X'.image L ∪ Y'.image R)) : e ∈ Y'.image R :=
    from_marked_side (hF.mono_right (Finset.subset_union_right)) hLR.symm (subL X') he
      (by simpa only [Finset.union_comm (X'.image L) (Y'.image R)] using hm)
  constructor
  · rintro ⟨a, ha⟩
    have hgrid : matchingCells a ⊆ F ∪ (X.image L ∪ Y.image R) :=
      fun _ he => (Finset.mem_inter.mp (ha he)).1
    obtain ⟨hl, hr⟩ := counts a (hgrid.trans (Finset.union_subset_union_right
      (Finset.union_subset_union (subL X) (subR Y))))
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hl
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hr
    have hx' : x ∈ matchingCells a ∩ DL := by rw [hx]; exact Finset.mem_singleton_self _
    have hy' : y ∈ matchingCells a ∩ DR := by rw [hy]; exact Finset.mem_singleton_self _
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp
      (onlyL (Finset.mem_inter.mp hx').2 (hgrid (Finset.mem_inter.mp hx').1))
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp
      (onlyR (Finset.mem_inter.mp hy').2 (hgrid (Finset.mem_inter.mp hy').1))
    refine ⟨i, hi, j, hj, ⟨a, ?_⟩, (Finset.mem_sdiff.mp
      (Finset.mem_inter.mp (ha (Finset.mem_inter.mp hy').1)).2).2⟩
    intro e he
    refine Finset.mem_inter.mpr ⟨?_, (Finset.mem_sdiff.mp (Finset.mem_inter.mp (ha he)).2).1⟩
    rcases Finset.mem_union.mp (hgrid he) with h | h
    · exact Finset.mem_union_left _ h
    · apply Finset.mem_union_right
      rcases Finset.mem_union.mp h with h | h
      · have hm : e ∈ matchingCells a ∩ DL := Finset.mem_inter.mpr ⟨he, subL X h⟩
        rw [hx] at hm
        exact Finset.mem_union_left _ ((Finset.image_singleton L i).symm ▸ hm)
      · have hm : e ∈ matchingCells a ∩ DR := Finset.mem_inter.mpr ⟨he, subR Y h⟩
        rw [hy] at hm
        exact Finset.mem_union_right _ ((Finset.image_singleton R j).symm ▸ hm)
  · rintro ⟨i, hi, j, hj, ⟨a, ha⟩, hjS⟩
    refine ⟨a, fun e he => ?_⟩
    have hm := (Finset.mem_inter.mp (ha he)).1
    have grow : F ∪ (({i} : Finset (Fin p)).image L ∪ ({j} : Finset (Fin q)).image R) ⊆
        F ∪ (X.image L ∪ Y.image R) := Finset.union_subset_union_right
      (Finset.union_subset_union
        (Finset.image_subset_image (Finset.singleton_subset_iff.mpr hi))
        (Finset.image_subset_image (Finset.singleton_subset_iff.mpr hj)))
    refine Finset.mem_inter.mpr ⟨grow hm, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (ha he)).2, ?_⟩⟩
    intro heS
    have eq : e = R j := by
      simpa only [Finset.image_singleton, Finset.mem_singleton] using onlyR (hS heS) hm
    exact hjS (eq ▸ heS)

private lemma deletion_solution {p q n : ℕ} (L : Fin p → Edge n) (R : Fin q → Edge n)
    (F H : Finset (Edge n)) (E : Fin p → Fin q → Prop) (bad : Fin q → Finset (Fin p))
    (hR : Function.Injective R) (hbad : ∀ i j, i ∈ bad j ↔ ¬ E i j) :
    let DL := Finset.univ.image L
    let DR := Finset.univ.image R
    Disjoint DL DR → Disjoint F (DL ∪ DR) →
    (∀ a : Equiv.Perm (Fin n), matchingCells a ⊆ F ∪ (DL ∪ DR) →
      (matchingCells a ∩ DL).card = 1 ∧ (matchingCells a ∩ DR).card = 1) →
    ∃ T : Finset (Edge n), T ⊆ DR ∧
      (∀ X Y, queryHit L R F (H \ T) X Y ↔
        ∃ i ∈ X, ∃ j ∈ Y, E i j ∧ ¬ queryHit L R F H (bad j) {j} ∧
          queryHit L R F H (insert i (bad j)) {j}) ∧
      (∀ U : Finset (Edge n), U ⊆ DR →
        (∀ i j, queryHit L R F (H \ U) {i} {j} → E i j) →
          ∀ X Y, queryHit L R F (H \ U) X Y → queryHit L R F (H \ T) X Y) := by
  classical
  intro DL DR hLR hF counts
  have pairs := hit_pairs L R F hLR hF counts H
  let P (i : Fin p) (j : Fin q) := queryHit L R F H {i} {j}
  let B (j : Fin q) := queryHit L R F H (bad j) {j}
  have base (X : Finset (Fin p)) (Y : Finset (Fin q)) :
      queryHit L R F H X Y ↔ ∃ i ∈ X, ∃ j ∈ Y, P i j := by
    simpa only [Finset.sdiff_empty, Finset.notMem_empty, not_false_eq_true, and_true]
      using pairs ∅ (Finset.empty_subset _) X Y
  have oneColumn (X : Finset (Fin p)) (j : Fin q) :
      queryHit L R F H X {j} ↔ ∃ i ∈ X, P i j := by
    constructor
    · intro hx
      obtain ⟨i, hi, k, hk, hp⟩ := (base X {j}).mp hx
      exact ⟨i, hi, Finset.mem_singleton.mp hk ▸ hp⟩
    · rintro ⟨i, hi, hp⟩
      exact (base X {j}).mpr ⟨i, hi, j, Finset.mem_singleton_self _, hp⟩
  have badColumn (j : Fin q) : B j ↔ ∃ i, ¬ E i j ∧ P i j := by
    change queryHit L R F H (bad j) {j} ↔ _
    simp only [oneColumn, hbad]
  have test (i : Fin p) (j : Fin q) :
      queryHit L R F H (insert i (bad j)) {j} ↔ P i j ∨ B j := by
    rw [oneColumn]
    constructor
    · rintro ⟨k, hk, hp⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact Or.inl hp
      · exact Or.inr ((oneColumn (bad j) j).mpr ⟨k, hk, hp⟩)
    · rintro (hp | hb)
      · exact ⟨i, Finset.mem_insert_self _ _, hp⟩
      · obtain ⟨k, hk, hp⟩ := (oneColumn (bad j) j).mp hb
        exact ⟨k, Finset.mem_insert_of_mem hk, hp⟩
  -- Each deleted mark has a singleton query that realizes a forbidden pair.
  let T := (Finset.univ.filter B).image R
  have hT : T ⊆ DR := Finset.image_subset_image (Finset.filter_subset _ _)
  have memT (j : Fin q) : R j ∈ T ↔ B j := by
    constructor
    · intro hj
      obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hj
      exact hR he ▸ (Finset.mem_filter.mp hk).2
    · intro hj
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
  refine ⟨T, hT, ?_, ?_⟩
  · intro X Y
    rw [pairs T hT]
    constructor
    · rintro ⟨i, hi, j, hj, hp, hn⟩
      have hb : ¬ B j := fun hb => hn ((memT j).mpr hb)
      have he : E i j := by
        by_contra hne
        exact hb ((badColumn j).mpr ⟨i, hne, hp⟩)
      exact ⟨i, hi, j, hj, he, hb, (test i j).mpr (Or.inl hp)⟩
    · rintro ⟨i, hi, j, hj, _, hb, ht⟩
      have hp := ((test i j).mp ht).resolve_right hb
      exact ⟨i, hi, j, hj, hp, fun hmem => hb ((memT j).mp hmem)⟩
  · intro U hU sound X Y hx
    obtain ⟨i, hi, j, hj, hp, hjU⟩ := (pairs U hU X Y).mp hx
    have hb : ¬ B j := by
      intro hb
      obtain ⟨k, hne, hk⟩ := (badColumn j).mp hb
      have hu := (pairs U hU {k} {j}).mpr
        ⟨k, Finset.mem_singleton_self _, j, Finset.mem_singleton_self _, hk, hjU⟩
      exact hne (sound k j hu)
    exact (pairs T hT X Y).mpr ⟨i, hi, j, hj, hp, fun hmem => hb ((memT j).mp hmem)⟩

private def edgeDecider (n : ℕ) : DecidableEq (Edge n) := inferInstance

private def finDecider (n : ℕ) : DecidableEq (Fin n) := inferInstance

private lemma with_deciders {p q n : ℕ} (hp : 0 < p) (hq : 0 < q)
    (edgeEq : DecidableEq (Edge n)) (vertexEq : DecidableEq (Fin n))
    (indexEq : DecidableEq (Fin p)) :
    letI : DecidableEq (Edge n) := edgeEq
    letI : DecidableEq (Fin n) := vertexEq
    letI : DecidableEq (Fin p) := indexEq
    ∀ (L : Fin p → Edge n) (R : Fin q → Edge n) (F K : Finset (Edge n)),
      let DL := Finset.univ.image L
      let DR := Finset.univ.image R
      let W := F ∪ (DL ∪ DR)
      let cells := fun a : Equiv.Perm (Fin n) =>
        Finset.univ.image (fun r : Fin n => (r, a r))
      let hit := fun (H : Finset (Edge n)) (X : Finset (Fin p)) (Y : Finset (Fin q)) =>
        ∃ a : Equiv.Perm (Fin n), cells a ⊆ (F ∪ (X.image L ∪ Y.image R)) ∩ H
      Function.Injective L → Function.Injective R → Disjoint DL DR →
      Disjoint F (DL ∪ DR) → K.card ≤ p + q - 2 →
      (∀ Z : Finset (Edge n), Z ⊆ W \ K → Z.Nonempty →
        Z.card < (Z.image Prod.fst).card + (Z.image Prod.snd).card) →
      (∀ i j, ∃ a : Equiv.Perm (Fin n), cells a ⊆ W ∧
        cells a ∩ DL = {L i} ∧ cells a ∩ DR = {R j}) →
      ∀ (E : Fin p → Fin q → Prop) (H : Finset (Edge n)) (bad : Fin q → Finset (Fin p)),
        (∀ i j, i ∈ bad j ↔ ¬ E i j) →
        ∃ T : Finset (Edge n), T ⊆ DR ∧
          (∀ X Y, hit (H \ T) X Y ↔
            ∃ i ∈ X, ∃ j ∈ Y, E i j ∧ ¬ hit H (bad j) {j} ∧
              hit H (insert i (bad j)) {j}) ∧
          (∀ U : Finset (Edge n), U ⊆ DR →
            (∀ i j, hit (H \ U) {i} {j} → E i j) →
              ∀ X Y, hit (H \ U) X Y → hit (H \ T) X Y) := by
  have he : edgeEq = edgeDecider n := Subsingleton.elim _ _
  have hv : vertexEq = finDecider n := Subsingleton.elim _ _
  have hi : indexEq = finDecider p := Subsingleton.elim _ _
  rw [he, hv, hi]
  intro L R F K DL DR W cells hit hL hR hLR hF hK forest pairs E H bad hbad
  exact deletion_solution L R F H E bad hR hbad hLR hF
    (all_mark_counts hp hq L R W K hL hR hLR hK forest pairs)

end PEqualNP.Outside.L_pcx_731

theorem PEqualNP.Outside.L_pcx_731 : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p q n : Nat), 0 < p → 0 < q →
  ∀ (L : Fin p → Fin n × Fin n) (R : Fin q → Fin n × Fin n)
    (F K : Finset (Fin n × Fin n)),
    let DL := Finset.univ.image L
    let DR := Finset.univ.image R
    let W := F ∪ (DL ∪ DR)
    let cells := fun a : Equiv.Perm (Fin n) =>
      Finset.univ.image (fun r : Fin n => (r, a r))
    let hit := fun (H : Finset (Fin n × Fin n)) (X : Finset (Fin p)) (Y : Finset (Fin q)) =>
      ∃ a : Equiv.Perm (Fin n), cells a ⊆ (F ∪ (X.image L ∪ Y.image R)) ∩ H
    Function.Injective L → Function.Injective R → Disjoint DL DR →
    Disjoint F (DL ∪ DR) → K ⊆ W → K.card ≤ p + q - 2 →
    (∀ Z : Finset (Fin n × Fin n), Z ⊆ W \ K → Z.Nonempty →
      Z.card < (Z.image Prod.fst).card + (Z.image Prod.snd).card) →
    (∀ i j, ∃ a : Equiv.Perm (Fin n), cells a ⊆ W ∧
      cells a ∩ DL = {L i} ∧ cells a ∩ DR = {R j}) →
    ∀ (E : Fin p → Fin q → Prop) (H : Finset (Fin n × Fin n)),
      let bad := fun j => Finset.univ.filter (fun i => ¬ E i j)
      ∃ T : Finset (Fin n × Fin n), T ⊆ DR ∧
        (∀ X Y, hit (H \ T) X Y ↔
          ∃ i ∈ X, ∃ j ∈ Y, E i j ∧ ¬ hit H (bad j) {j} ∧
            hit H (insert i (bad j)) {j}) ∧
        (∀ U : Finset (Fin n × Fin n), U ⊆ DR →
          (∀ i j, hit (H \ U) {i} {j} → E i j) →
            ∀ X Y, hit (H \ U) X Y → hit (H \ T) X Y)
) := by
  intro p q n hp hq L R F K DL DR W cells hit hL hR hLR hF _hWK hK forest pairs E H bad
  exact PEqualNP.Outside.L_pcx_731.with_deciders hp hq
    (fun _ _ => Classical.propDecidable _) (fun _ _ => Classical.propDecidable _)
    (fun _ _ => Classical.propDecidable _) L R F K hL hR hLR hF hK forest pairs E H bad
    (fun i j => by simp [bad])
