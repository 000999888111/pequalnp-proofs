import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace PEqualNP.Outside.L_pcx_732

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

private lemma matching_eq_from_coordinates {n : Nat} {W C : Finset (Edge n)}
    (vanish : ∀ v : balance W, (∀ e : C, v.val e.val = 0) → v = 0)
    {a b : Equiv.Perm (Fin n)} (ha : matchingCells a ⊆ W) (hb : matchingCells b ⊆ W)
    (h : ∀ e : C, incidence a e.val = incidence b e.val) : a = b := by
  have hv : matchingDifference ha hb = 0 := by
    apply vanish
    intro e
    exact sub_eq_zero.mpr (h e)
  apply Equiv.ext
  intro r
  have he := congrArg (fun z : balance W => z.val (r, a r)) hv
  change incidence a (r, a r) - incidence b (r, a r) = 0 at he
  have hm : (r, a r) ∈ matchingCells a := (mem_matchingCells a).mpr rfl
  have hmb : (r, a r) ∈ matchingCells b := by
    by_contra hn
    norm_num [incidence, hm, hn] at he
  exact ((mem_matchingCells _).mp hmb).symm

private lemma square_from_coordinates {n : Nat} {W C : Finset (Edge n)}
    (vanish : ∀ v : balance W, (∀ e : C, v.val e.val = 0) → v = 0)
    {a b c d : Equiv.Perm (Fin n)} (ha : matchingCells a ⊆ W) (hb : matchingCells b ⊆ W)
    (hc : matchingCells c ⊆ W) (hd : matchingCells d ⊆ W)
    (h : ∀ e : C, incidence a e.val + incidence b e.val =
      incidence c e.val + incidence d e.val) :
    ∀ e, incidence a e + incidence b e = incidence c e + incidence d e := by
  let v := matchingDifference ha hc + matchingDifference hb hd
  have hv : v = 0 := by
    apply vanish
    intro e
    change (incidence a e.val - incidence c e.val) +
      (incidence b e.val - incidence d e.val) = 0
    linarith only [h e]
  intro e
  have he := congrArg (fun z : balance W => z.val e) hv
  change (incidence a e - incidence c e) + (incidence b e - incidence d e) = 0 at he
  linarith only [he]

-- The marked coordinates exhaust the dimension allowed by the forest condition.
private lemma full_coordinates {n : Nat} {W K C A B : Finset (Edge n)}
    (hKC : K.card ≤ C.card)
    (forest : ∀ Z : Finset (Edge n), Z ⊆ W \ K → Z.Nonempty →
      Z.card < (Z.image Prod.fst).card + (Z.image Prod.snd).card)
    (hf : Function.Surjective
      ((restrictEdges C).comp ((balance W).subtype.comp (markBalance W A B).subtype))) :
    markBalance W A B = ⊤ ∧
      ∀ v : balance W, (∀ e : C, v.val e.val = 0) → v = 0 := by
  let G := markBalance W A B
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
  change C.card ≤ Module.finrank ℚ G at hlower
  have hC' : Module.finrank ℚ (balance W) ≤ C.card := hupper.trans hKC
  have hG' : C.card ≤ Module.finrank ℚ (balance W) := hlower.trans (Submodule.finrank_le G)
  refine ⟨Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le G)
    (hC'.trans hlower)), ?_⟩
  let gC := (restrictEdges C).comp (balance W).subtype
  have hs : Function.Surjective gC := by
    intro u
    obtain ⟨v, hv⟩ := hf u
    exact ⟨v.val, hv⟩
  have hdim : Module.finrank ℚ (balance W) = Module.finrank ℚ (C → ℚ) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact hC'.antisymm hG'
  have hi : Function.Injective gC :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := gC) hdim).mpr hs
  intro v hv
  apply hi
  funext e
  change v.val e.val = 0
  exact hv e

set_option maxHeartbeats 300000 in
private lemma grid_structure {p q n : ℕ} (hp : 0 < p) (hq : 0 < q)
    (L : Fin p → Edge n) (R : Fin q → Edge n) (W K : Finset (Edge n))
    (hL : Function.Injective L) (hR : Function.Injective R) :
    let DL := Finset.univ.image L
    let DR := Finset.univ.image R
    Disjoint DL DR → K.card ≤ p + q - 2 →
    (∀ Z : Finset (Edge n), Z ⊆ W \ K → Z.Nonempty →
      Z.card < (Z.image Prod.fst).card + (Z.image Prod.snd).card) →
    (∀ i j, ∃ a : Equiv.Perm (Fin n), matchingCells a ⊆ W ∧
      matchingCells a ∩ DL = {L i} ∧ matchingCells a ∩ DR = {R j}) →
    ∃ A : Fin p → Fin q → Equiv.Perm (Fin n),
      (∀ i j, matchingCells (A i j) ⊆ W ∧
        matchingCells (A i j) ∩ DL = {L i} ∧ matchingCells (A i j) ∩ DR = {R j}) ∧
      (∀ b : Equiv.Perm (Fin n), matchingCells b ⊆ W →
        (matchingCells b ∩ DL).card = 1 ∧ (matchingCells b ∩ DR).card = 1) ∧
      (∀ i j (b : Equiv.Perm (Fin n)), matchingCells b ⊆ W →
        matchingCells b ∩ DL = {L i} → matchingCells b ∩ DR = {R j} → b = A i j) ∧
      (∀ i i' j j' e, incidence (A i j) e + incidence (A i' j') e =
        incidence (A i j') e + incidence (A i' j) e) := by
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
  have hKC : K.card ≤ C.card := hK.trans hC.ge
  obtain ⟨hfull, vanish⟩ := full_coordinates (A := DL) (B := DR) hKC forest hf
  refine ⟨a, fun i j => ⟨ha i j, hleft i j, hright i j⟩, ?_, ?_, ?_⟩
  · intro b hb
    let v := matchingDifference hb (ha i₀ j₀)
    have hv : v ∈ G := by
      change v ∈ markBalance W DL DR
      rw [hfull]
      exact Submodule.mem_top
    change (∑ e ∈ DL, v.val e) = 0 ∧ (∑ e ∈ DR, v.val e) = 0 at hv
    obtain ⟨hvl, hvr⟩ := hv
    rw [sum_matchingDifference, hleft i₀ j₀, Finset.card_singleton, sub_eq_zero] at hvl
    rw [sum_matchingDifference, hright i₀ j₀, Finset.card_singleton, sub_eq_zero] at hvr
    exact ⟨Nat.cast_injective hvl, Nat.cast_injective hvr⟩
  · intro i j b hb hbl hbr
    apply matching_eq_from_coordinates (C := C) vanish hb (ha i j)
    intro e
    rcases Finset.mem_union.mp e.property with he | he
    · have hd := (Finset.mem_erase.mp he).2
      rw [incidence_on_marks hbl hd, incidence_on_marks (hleft i j) hd]
    · have hd := (Finset.mem_erase.mp he).2
      rw [incidence_on_marks hbr hd, incidence_on_marks (hright i j) hd]
  · intro i i' j j'
    apply square_from_coordinates (C := C) vanish (ha i j) (ha i' j') (ha i j') (ha i' j)
    intro e
    linarith only [coordinates i j e, coordinates i' j' e, coordinates i j' e, coordinates i' j e]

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


private noncomputable def select {ι : Type*} [Fintype ι] (P : ι → Prop) : Finset ι :=
  @Finset.filter ι P (fun i => Classical.propDecidable (P i)) Finset.univ

private lemma mem_select {ι : Type*} [Fintype ι] {P : ι → Prop} {i : ι} :
    i ∈ select P ↔ P i := by
  simp [select]

private lemma count_select {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    (∑ i, if P i then (1 : Nat) else 0) = (select P).card := by
  have he : Finset.univ.filter P = select P := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_select]
  rw [← Finset.sum_filter, he]
  simp

private lemma hall_select {ι κ : Type*} [Fintype ι] [Fintype κ] (rel : ι → κ → Prop) :
    (∀ I : Finset ι, I.card ≤ (select fun j => ∃ i ∈ I, rel i j).card) ↔
      ∃ f : ι → κ, Function.Injective f ∧ ∀ i, rel i (f i) := by
  classical
  have h (I : Finset ι) :
      (I.biUnion fun i => select (rel i)) = select (fun j => ∃ i ∈ I, rel i j) := by
    ext j
    simp only [Finset.mem_biUnion, mem_select]
  simpa only [h, mem_select] using
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun i => select (rel i)))

private lemma adjust_cover {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → Nat) (f g : ι → Nat) (S T : Finset ι)
    (h : ∀ i j, d i j ≤ f i + g j) (hf : ∀ i ∈ S, 0 < f i)
    (hstrict : ∀ i ∈ S, ∀ j ∉ T, d i j < f i + g j) :
    ∃ f' g' : ι → Nat, (∀ i j, d i j ≤ f' i + g' j) ∧
      (∑ i, f' i) + (∑ j, g' j) + S.card = (∑ i, f i) + (∑ j, g j) + T.card := by
  classical
  let f' (i : ι) := f i - (if i ∈ S then 1 else 0)
  let g' (j : ι) := g j + (if j ∈ T then 1 else 0)
  have hcard (U : Finset ι) : (∑ i, if i ∈ U then (1 : Nat) else 0) = U.card := by
    rw [count_select]
    congr 1
    ext i
    exact mem_select
  have hfs : (∑ i, f' i) + S.card = ∑ i, f i := by
    rw [← hcard S, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · have hp := hf i hi
      simp only [f', if_pos hi]
      omega
    · simp [f', hi]
  have hgs : (∑ j, g' j) = (∑ j, g j) + T.card := by
    simp only [g', Finset.sum_add_distrib, hcard]
  refine ⟨f', g', ?_, by omega⟩
  intro i j
  have hij := h i j
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ T
    · simp only [f', g', if_pos hi, if_pos hj]
      omega
    · have hlt := hstrict i hi j hj
      simp only [f', g', if_pos hi, if_neg hj]
      omega
  · simp only [f', g', if_neg hi]
    omega

-- A minimum integral cover has a tight perfect matching by Hall's theorem.
private lemma square_cover {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ι → Nat) :
    ∃ (f g : ι → Nat) (σ : Equiv.Perm ι), (∀ i j, d i j ≤ f i + g j) ∧
      (∑ i, f i) + (∑ j, g j) = ∑ i, d i (σ i) := by
  classical
  let cost (f g : ι → Nat) := (∑ i, f i) + (∑ j, g j)
  let feasible (k : Nat) := ∃ f g : ι → Nat, (∀ i j, d i j ≤ f i + g j) ∧ cost f g = k
  have ex : ∃ k, feasible k := by
    let f (i : ι) := ∑ j, d i j
    refine ⟨cost f (fun _ => 0), f, (fun _ => 0), ?_, rfl⟩
    intro i j
    simpa [f] using (Finset.single_le_sum (f := d i) (fun x _ => Nat.zero_le (d i x))
      (Finset.mem_univ j))
  obtain ⟨f, g, h, hk⟩ := Nat.find_spec ex
  have mincost (f' g' : ι → Nat) (h' : ∀ i j, d i j ≤ f' i + g' j) :
      cost f g ≤ cost f' g' := by
    rw [hk]
    exact Nat.find_min' ex ⟨f', g', h', rfl⟩
  let tight (i j : ι) := d i j = f i + g j
  have hc (S : Finset ι) : S.card ≤ (select fun j => ∃ i ∈ S, tight i j).card := by
    let T := select fun j => ∃ i ∈ S, tight i j
    change S.card ≤ T.card
    by_contra! hbad
    have strict (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∉ T) :
        d i j < f i + g j := by
      exact lt_of_le_of_ne (h i j) (fun he => hj (mem_select.mpr ⟨i, hi, he⟩))
    by_cases hf : ∀ i ∈ S, 0 < f i
    · obtain ⟨f', g', hh, he⟩ := adjust_cover d f g S T h hf strict
      have hm := mincost f' g' hh
      change cost f' g' + S.card = cost f g + T.card at he
      omega
    · push Not at hf
      obtain ⟨i₀, hi₀, hz⟩ := hf
      let S' := Finset.univ \ T
      let T' := Finset.univ \ S
      have hg (j : ι) (hj : j ∈ S') : 0 < g j := by
        have hh := strict i₀ hi₀ j (Finset.mem_sdiff.mp hj).2
        omega
      have hst (j : ι) (hj : j ∈ S') (i : ι) (hi : i ∉ T') :
          d i j < g j + f i := by
        have hi' : i ∈ S := by simpa [T'] using hi
        simpa only [Nat.add_comm] using strict i hi' j (Finset.mem_sdiff.mp hj).2
      obtain ⟨g', f', hh, he⟩ := adjust_cover (fun j i => d i j) g f S' T'
        (fun j i => by simpa only [Nat.add_comm] using h i j) hg hst
      have hm := mincost f' g' (fun i j => by simpa only [Nat.add_comm] using hh j i)
      have hS : S'.card + T.card = (Finset.univ : Finset ι).card :=
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
      have hT : T'.card + S.card = (Finset.univ : Finset ι).card :=
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      change cost f g ≤ cost f' g' at hm
      simp only [cost] at hm
      omega
  obtain ⟨r, hri, hrt⟩ := (hall_select tight).mp hc
  let σ := Equiv.ofBijective r ⟨hri, Finite.surjective_of_injective hri⟩
  refine ⟨f, g, σ, h, ?_⟩
  calc
    _ = (∑ i, f i) + (∑ i, g (σ i)) := by rw [Equiv.sum_comp σ g]
    _ = ∑ i, d i (σ i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact (hrt i).symm

private def pad {p q : Nat} (d : Fin p → Fin q → Nat) :
    (Fin p ⊕ Fin q) → (Fin p ⊕ Fin q) → Nat
  | .inl i, .inr j => d i j
  | _, _ => 0

private lemma weighted_cover {p q t : Nat} (d : Fin p → Fin q → Nat)
    (bound : ∀ M : Finset (Fin p × Fin q),
      (M.image Prod.fst).card = M.card → (M.image Prod.snd).card = M.card →
        (∑ e ∈ M, d e.1 e.2) ≤ t) :
    ∃ f : Fin p → Nat, ∃ g : Fin q → Nat, (∀ i j, d i j ≤ f i + g j) ∧
      (∑ i, f i) + (∑ j, g j) ≤ t := by
  classical
  obtain ⟨f, g, σ, hf, he⟩ := square_cover (pad d)
  let M := select fun e : Fin p × Fin q => σ (.inl e.1) = .inr e.2
  have memM (e : Fin p × Fin q) : e ∈ M ↔ σ (.inl e.1) = .inr e.2 :=
    mem_select (P := fun e : Fin p × Fin q => σ (.inl e.1) = .inr e.2)
  have hfst : Set.InjOn Prod.fst (↑M : Set (Fin p × Fin q)) := by
    rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' (rfl : i = i')
    have h₁ := ((memM _).mp hij : σ (.inl i) = .inr j)
    have h₂ := ((memM _).mp hij' : σ (.inl i) = .inr j')
    rw [h₁] at h₂
    simpa using h₂
  have hsnd : Set.InjOn Prod.snd (↑M : Set (Fin p × Fin q)) := by
    rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' (rfl : j = j')
    have h₁ := ((memM _).mp hij : σ (.inl i) = .inr j)
    have h₂ := ((memM _).mp hij' : σ (.inl i') = .inr j)
    have hp := σ.injective (h₁.trans h₂.symm)
    simpa using hp
  let U := select fun x : Fin p ⊕ Fin q => ∃ j : Fin q, σ x = .inr j ∧
    ∃ i : Fin p, x = .inl i
  have hsum : (∑ e ∈ M, d e.1 e.2) = ∑ x ∈ U, pad d x (σ x) := by
    refine Finset.sum_bij (fun e _ => Sum.inl e.1) ?_ ?_ ?_ ?_
    · intro e hm
      exact mem_select.mpr ⟨e.2, (memM _).mp hm, e.1, rfl⟩
    · intro e he e' he' hh
      exact hfst he he' (Sum.inl.inj hh)
    · intro x hx
      obtain ⟨j, hj, i, rfl⟩ := mem_select.mp hx
      exact ⟨(i, j), (memM _).mpr hj, rfl⟩
    · intro e hm
      rw [((memM _).mp hm : σ (.inl e.1) = .inr e.2)]
      rfl
  have hallSum : (∑ x, pad d x (σ x)) = ∑ x ∈ U, pad d x (σ x) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ U)
    intro x _ hx
    cases x with
    | inl i =>
      cases hσ : σ (.inl i) with
      | inl k => simp [pad, hσ]
      | inr j => exact (hx (mem_select.mpr ⟨j, hσ, i, rfl⟩)).elim
    | inr j => cases hσ : σ (.inr j) <;> simp [pad, hσ]
  have hb := bound M (Finset.card_image_of_injOn hfst) (Finset.card_image_of_injOn hsnd)
  rw [← hsum] at hallSum
  rw [hallSum] at he
  refine ⟨fun i => f (.inl i), fun j => g (.inr j), fun i j => hf (.inl i) (.inr j), ?_⟩
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at he
  change (∑ i : Fin p, f (.inl i)) + (∑ j : Fin q, g (.inr j)) ≤ t
  omega

private def rectangle {p q : Nat} (A : Finset (Fin p)) (B : Finset (Fin q))
    (X : Finset (Fin p)) (Y : Finset (Fin q)) : Prop :=
  (∃ i ∈ X, i ∈ A) ∧ (∃ j ∈ Y, j ∈ B)

private def board {p q n : Nat} (L : Fin p → Edge n) (R : Fin q → Edge n)
    (F : Finset (Edge n)) (X : Finset (Fin p)) (Y : Finset (Fin q)) : Finset (Edge n) :=
  F ∪ (X.image L ∪ Y.image R)

private lemma board_queries {p q n : Nat} (hp : 0 < p) (hq : 0 < q)
    (L : Fin p → Edge n) (R : Fin q → Edge n) (F K : Finset (Edge n))
    (hL : Function.Injective L) (hR : Function.Injective R) :
    let DL := Finset.univ.image L
    let DR := Finset.univ.image R
    let W := F ∪ (DL ∪ DR)
    Disjoint DL DR → Disjoint F (DL ∪ DR) → K.card ≤ p + q - 2 →
    (∀ Z : Finset (Edge n), Z ⊆ W \ K → Z.Nonempty →
      Z.card < (Z.image Prod.fst).card + (Z.image Prod.snd).card) →
    (∀ i j, ∃ b : Equiv.Perm (Fin n), matchingCells b ⊆ W ∧
      matchingCells b ∩ DL = {L i} ∧ matchingCells b ∩ DR = {R j}) →
    (∀ H, ∃ (A : Finset (Fin p)) (B : Finset (Fin q)), ∀ X Y,
      queryHit L R F H X Y ↔ rectangle A B X Y) ∧
    (∀ A B X Y, queryHit L R F (board L R F A B) X Y ↔ rectangle A B X Y) := by
  classical
  intro DL DR W hLR hF hK forest pairs
  obtain ⟨a, hw, hc, hu, hadd⟩ := grid_structure hp hq L R W K hL hR hLR hK forest pairs
  have subL (X : Finset (Fin p)) : X.image L ⊆ DL :=
    Finset.image_subset_image (Finset.subset_univ _)
  have subR (Y : Finset (Fin q)) : Y.image R ⊆ DR :=
    Finset.image_subset_image (Finset.subset_univ _)
  have onlyL {X : Finset (Fin p)} {Y : Finset (Fin q)} {e : Edge n}
      (he : e ∈ DL) (hm : e ∈ board L R F X Y) : e ∈ X.image L :=
    from_marked_side (hF.mono_right Finset.subset_union_left) hLR (subR Y) he hm
  have onlyR {X : Finset (Fin p)} {Y : Finset (Fin q)} {e : Edge n}
      (he : e ∈ DR) (hm : e ∈ board L R F X Y) : e ∈ Y.image R :=
    from_marked_side (hF.mono_right Finset.subset_union_right) hLR.symm (subL X) he
      (by simpa only [board, Finset.union_comm (X.image L) (Y.image R)] using hm)
  have board_subset (X : Finset (Fin p)) (Y : Finset (Fin q)) : board L R F X Y ⊆ W :=
    Finset.union_subset_union_right (Finset.union_subset_union (subL X) (subR Y))
  have witness_board (i : Fin p) (j : Fin q) (X : Finset (Fin p)) (Y : Finset (Fin q)) :
      matchingCells (a i j) ⊆ board L R F X Y ↔ i ∈ X ∧ j ∈ Y := by
    obtain ⟨hW, hl, hr⟩ := hw i j
    constructor
    · intro hb
      have hli : L i ∈ matchingCells (a i j) ∩ DL := by rw [hl]; exact Finset.mem_singleton_self _
      have hrj : R j ∈ matchingCells (a i j) ∩ DR := by rw [hr]; exact Finset.mem_singleton_self _
      obtain ⟨i', hi', he⟩ := Finset.mem_image.mp
        (onlyL (Finset.mem_inter.mp hli).2 (hb (Finset.mem_inter.mp hli).1))
      obtain ⟨j', hj', he'⟩ := Finset.mem_image.mp
        (onlyR (Finset.mem_inter.mp hrj).2 (hb (Finset.mem_inter.mp hrj).1))
      exact ⟨hL he ▸ hi', hR he' ▸ hj'⟩
    · rintro ⟨hi, hj⟩ e he
      rcases Finset.mem_union.mp (hW he) with hf | hd
      · exact Finset.mem_union_left _ hf
      · apply Finset.mem_union_right
        rcases Finset.mem_union.mp hd with hdl | hdr
        · have hem : e ∈ matchingCells (a i j) ∩ DL := Finset.mem_inter.mpr ⟨he, hdl⟩
          rw [hl, Finset.mem_singleton] at hem
          exact Finset.mem_union_left _ (hem ▸ Finset.mem_image_of_mem L hi)
        · have hem : e ∈ matchingCells (a i j) ∩ DR := Finset.mem_inter.mpr ⟨he, hdr⟩
          rw [hr, Finset.mem_singleton] at hem
          exact Finset.mem_union_right _ (hem ▸ Finset.mem_image_of_mem R hj)
  have hits (H : Finset (Edge n)) (X : Finset (Fin p)) (Y : Finset (Fin q)) :
      queryHit L R F H X Y ↔ ∃ i ∈ X, ∃ j ∈ Y, matchingCells (a i j) ⊆ H := by
    constructor
    · rintro ⟨b, hb⟩
      have hbX : matchingCells b ⊆ board L R F X Y :=
        fun _ he => (Finset.mem_inter.mp (hb he)).1
      have hbW := hbX.trans (board_subset X Y)
      obtain ⟨hl, hr⟩ := hc b hbW
      obtain ⟨l, hbl⟩ := Finset.card_eq_one.mp hl
      obtain ⟨r, hbr⟩ := Finset.card_eq_one.mp hr
      have hli : l ∈ matchingCells b ∩ DL := by rw [hbl]; exact Finset.mem_singleton_self _
      have hrj : r ∈ matchingCells b ∩ DR := by rw [hbr]; exact Finset.mem_singleton_self _
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp
        (onlyL (Finset.mem_inter.mp hli).2 (hbX (Finset.mem_inter.mp hli).1))
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp
        (onlyR (Finset.mem_inter.mp hrj).2 (hbX (Finset.mem_inter.mp hrj).1))
      have heq := hu i j b hbW hbl hbr
      refine ⟨i, hi, j, hj, ?_⟩
      rw [← heq]
      exact fun _ he => (Finset.mem_inter.mp (hb he)).2
    · rintro ⟨i, hi, j, hj, hh⟩
      exact ⟨a i j, fun _ he => Finset.mem_inter.mpr ⟨
        (witness_board i j X Y).mpr ⟨hi, hj⟩ he, hh he⟩⟩
  constructor
  · intro H
    let A := select fun i => ∃ j, matchingCells (a i j) ⊆ H
    let B := select fun j => ∃ i, matchingCells (a i j) ⊆ H
    refine ⟨A, B, fun X Y => (hits H X Y).trans ?_⟩
    constructor
    · rintro ⟨i, hi, j, hj, he⟩
      exact ⟨⟨i, hi, mem_select.mpr ⟨j, he⟩⟩, ⟨j, hj, mem_select.mpr ⟨i, he⟩⟩⟩
    · rintro ⟨⟨i, hi, hiA⟩, ⟨j, hj, hjB⟩⟩
      obtain ⟨j', h₁⟩ := mem_select.mp hiA
      obtain ⟨i', h₂⟩ := mem_select.mp hjB
      refine ⟨i, hi, j, hj, fun e he => ?_⟩
      by_contra hn
      have hn₁ : e ∉ matchingCells (a i j') := fun h => hn (h₁ h)
      have hn₂ : e ∉ matchingCells (a i' j) := fun h => hn (h₂ h)
      have heq := hadd i i' j' j e
      by_cases hother : e ∈ matchingCells (a i' j') <;>
        norm_num [incidence, hn₁, hn₂, he, hother] at heq
  · intro A B X Y
    rw [hits]
    simp only [witness_board, rectangle]
    constructor
    · rintro ⟨i, hi, j, hj, hiA, hjB⟩
      exact ⟨⟨i, hi, hiA⟩, ⟨j, hj, hjB⟩⟩
    · rintro ⟨⟨i, hi, hiA⟩, ⟨j, hj, hjB⟩⟩
      exact ⟨i, hi, j, hj, hiA, hjB⟩

private noncomputable def readBit {p q : Nat} {Mask : Type*}
    (Q : Mask → Finset (Fin p) → Finset (Fin q) → Prop)
    (H : Mask) (X : Finset (Fin p)) (Y : Finset (Fin q)) : Bool :=
  @decide (Q H X Y) (Classical.propDecidable _)

private lemma readBit_true {p q : Nat} {Mask : Type*}
    (Q : Mask → Finset (Fin p) → Finset (Fin q) → Prop)
    (H : Mask) (X : Finset (Fin p)) (Y : Finset (Fin q)) :
    readBit Q H X Y = true ↔ Q H X Y := by
  unfold readBit
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

private noncomputable def accepted {p q s : Nat} {Mask : Type*}
    (Q : Mask → Finset (Fin p) → Finset (Fin q) → Prop)
    (len : Fin s → Nat) (mask : (z : Fin s) → Fin (len z) → Mask)
    (dec : (z : Fin s) → (Fin (len z) → Bool) → Bool)
    (X : Finset (Fin p)) (Y : Finset (Fin q)) : Finset (Fin s) :=
  select fun z => dec z (fun h => readBit Q (mask z h) X Y) = true

private def works {p q s : Nat} {Mask : Type*}
    (Q : Mask → Finset (Fin p) → Finset (Fin q) → Prop)
    (a t : Nat) (w : Fin p → Fin q → Nat) : Prop :=
  ∃ (len : Fin s → Nat) (mask : (z : Fin s) → Fin (len z) → Mask)
    (dec : (z : Fin s) → (Fin (len z) → Bool) → Bool),
    (∑ z, len z) ≤ t ∧ ∀ X Y,
      let yes := (accepted Q len mask dec X Y).card
      (∀ i ∈ X, ∀ j ∈ Y, w i j ≤ yes) ∧
      ((∀ i ∈ X, ∀ j ∈ Y, w i j = 0) → yes ≤ a)

private def matching_bound {p q : Nat} (a t : Nat) (w : Fin p → Fin q → Nat) : Prop :=
  ∀ M : Finset (Fin p × Fin q),
    (M.image Prod.fst).card = M.card → (M.image Prod.snd).card = M.card →
      (∑ e ∈ M, (w e.1 e.2 - a)) ≤ t

private lemma sum_count {ι : Type*} (U : Finset ι) (P : ι → Prop) [DecidablePred P] :
    (∑ z ∈ U, if P z then (1 : Nat) else 0) = (U.filter P).card := by
  rw [← Finset.sum_filter]
  simp

private lemma sum_card_by_seed {α β : Type*} [Fintype β] [DecidableEq β] (M : Finset α)
    (D : α → Finset β) :
    (∑ e ∈ M, (D e).card) = ∑ z : β, (M.filter fun e => z ∈ D e).card := by
  classical
  calc
    _ = ∑ e ∈ M, ∑ z : β, if z ∈ D e then (1 : Nat) else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      rw [sum_count]
      congr 1
      ext z
      simp
    _ = ∑ z : β, ∑ e ∈ M, if z ∈ D e then (1 : Nat) else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun _ _ => sum_count _ _)

private lemma probes_necessary {p q s : Nat} {Mask : Type*}
    (Q : Mask → Finset (Fin p) → Finset (Fin q) → Prop)
    (shapes : ∀ H, ∃ A B, ∀ X Y, Q H X Y ↔ rectangle A B X Y)
    (a t : Nat) (w : Fin p → Fin q → Nat)
    (hcycle : ∀ i i' j j', i ≠ i' → j ≠ j' → 0 < w i j → 0 < w i j' →
      0 < w i' j → w i' j' = 0) :
    works (s := s) Q a t w → matching_bound a t w := by
  classical
  rintro ⟨len, mask, dec, hlen, hworks⟩ M hfst hsnd
  have hfi := Finset.injOn_of_card_image_eq hfst
  have hsi := Finset.injOn_of_card_image_eq hsnd
  -- In each column, use every zero-weight row in the comparison input.
  let bad (j : Fin q) := select fun i => w i j = 0
  have membad (i : Fin p) (j : Fin q) : i ∈ bad j ↔ w i j = 0 :=
    mem_select (P := fun x => w x j = 0)
  let pos (e : Fin p × Fin q) := accepted Q len mask dec (insert e.1 (bad e.2)) {e.2}
  let neg (e : Fin p × Fin q) := accepted Q len mask dec (bad e.2) {e.2}
  let D (e : Fin p × Fin q) := pos e \ neg e
  have hd (e : Fin p × Fin q) : w e.1 e.2 - a ≤ (D e).card := by
    have hpos : w e.1 e.2 ≤ (pos e).card :=
      (hworks _ _).1 e.1 (Finset.mem_insert_self _ _) e.2 (Finset.mem_singleton_self _)
    have hneg : (neg e).card ≤ a := by
      apply (hworks _ _).2
      intro i hi j hj
      rw [Finset.mem_singleton.mp hj]
      exact (membad _ _).mp hi
    have hinc : pos e ⊆ D e ∪ neg e := by
      intro z hz
      by_cases hn : z ∈ neg e
      · exact Finset.mem_union_right _ hn
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hn⟩)
    have hbar := (Finset.card_le_card hinc).trans (Finset.card_union_le (D e) (neg e))
    omega
  have hchange (z : Fin s) (e : Fin p × Fin q) (hz : z ∈ D e) :
      ∃ h : Fin (len z), Q (mask z h) (insert e.1 (bad e.2)) {e.2} ∧
        ¬ Q (mask z h) (bad e.2) {e.2} := by
    obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hz
    have hp' := mem_select.mp hp
    have hn' := fun hn' => hn (mem_select.mpr hn')
    by_contra! hnone
    apply hn'
    have heq : (fun h => readBit Q (mask z h) (insert e.1 (bad e.2)) {e.2}) =
        fun h => readBit Q (mask z h) (bad e.2) {e.2} := by
      funext h
      apply Bool.eq_iff_iff.mpr
      rw [readBit_true, readBit_true]
      refine ⟨hnone h, ?_⟩
      obtain ⟨A, B, hAB⟩ := shapes (mask z h)
      rw [hAB, hAB]
      rintro ⟨⟨i, hi, hiA⟩, hj⟩
      exact ⟨⟨i, Finset.mem_insert_of_mem hi, hiA⟩, hj⟩
    change dec z (fun h => readBit Q (mask z h) (bad e.2) {e.2}) = true
    rw [← heq]
    exact hp'
  have hone (z : Fin s) (h : Fin (len z)) (e e' : Fin p × Fin q)
      (he : e ∈ M) (he' : e' ∈ M)
      (hpos : Q (mask z h) (insert e.1 (bad e.2)) {e.2})
      (hneg : ¬ Q (mask z h) (bad e.2) {e.2})
      (hpos' : Q (mask z h) (insert e'.1 (bad e'.2)) {e'.2})
      (hneg' : ¬ Q (mask z h) (bad e'.2) {e'.2}) : e = e' := by
    obtain ⟨A, B, hab⟩ := shapes (mask z h)
    have info (v : Fin p × Fin q)
        (hp : Q (mask z h) (insert v.1 (bad v.2)) {v.2})
        (hn : ¬ Q (mask z h) (bad v.2) {v.2}) :
        v.1 ∈ A ∧ ∀ i ∈ A, 0 < w i v.2 := by
      obtain ⟨⟨i, hi, hiA⟩, hj⟩ := (hab _ _).mp hp
      have hz (k : Fin p) (hk : k ∈ A) : k ∉ bad v.2 := by
        intro hkb
        exact hn ((hab _ _).mpr ⟨⟨k, hkb, hk⟩, hj⟩)
      have hi' := (Finset.mem_insert.mp hi).resolve_right (hz i hiA)
      refine ⟨hi' ▸ hiA, fun k hk => Nat.pos_of_ne_zero ?_⟩
      exact fun heq => hz k hk ((membad k v.2).mpr heq)
    obtain ⟨hA, hcol⟩ := info e hpos hneg
    obtain ⟨hA', hcol'⟩ := info e' hpos' hneg'
    by_contra hne
    have hi : e.1 ≠ e'.1 := fun heq => hne (hfi he he' heq)
    have hj : e.2 ≠ e'.2 := fun heq => hne (hsi he he' heq)
    exact (Nat.ne_of_gt (hcol' e'.1 hA'))
      (hcycle _ _ _ _ hi hj (hcol _ hA) (hcol' _ hA) (hcol _ hA'))
  have hz (z : Fin s) : (M.filter fun e => z ∈ D e).card ≤ len z := by
    let J := M.filter fun e => z ∈ D e
    have ex (e : J) := hchange z e.val (Finset.mem_filter.mp e.property).2
    choose f hf using ex
    have hi : Function.Injective f := by
      intro e e' heq
      apply Subtype.ext
      have h₁ := hf e
      have h₂ := hf e'
      rw [← heq] at h₂
      exact hone z (f e) _ _ (Finset.mem_filter.mp e.property).1
        (Finset.mem_filter.mp e'.property).1 h₁.1 h₁.2 h₂.1 h₂.2
    change J.card ≤ len z
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hi
  calc
    _ ≤ ∑ e ∈ M, (D e).card := Finset.sum_le_sum fun e _ => hd e
    _ = ∑ z : Fin s, (M.filter fun e => z ∈ D e).card := sum_card_by_seed M D
    _ ≤ ∑ z : Fin s, len z := Finset.sum_le_sum fun z _ => hz z
    _ ≤ t := hlen

private lemma probes_sufficient {p q s : Nat} {Mask : Type*}
    (Q : Mask → Finset (Fin p) → Finset (Fin q) → Prop)
    (realize : ∀ (A : Finset (Fin p)) (B : Finset (Fin q)),
      ∃ H, ∀ X Y, Q H X Y ↔ rectangle A B X Y)
    (a t : Nat) (w : Fin p → Fin q → Nat) (ha : a ≤ s) (hw : ∀ i j, w i j ≤ s) :
    matching_bound a t w → works (s := s) Q a t w := by
  classical
  intro hb
  obtain ⟨f, g, hfg, hcost⟩ := weighted_cover (fun i j => w i j - a) hb
  choose code hcode using realize
  let C := Fin p ⊕ Fin q
  let centers : C → Mask := fun c => match c with
    | .inl i => code {i} (select fun j => 0 < w i j)
    | .inr j => code (select fun i => 0 < w i j) {j}
  -- Left centers use the earliest non-baseline seeds and right centers the latest.
  let on (z : Fin s) (c : C) : Prop :=
    a ≤ z.val ∧ match c with
      | .inl i => z.val - a < f i
      | .inr j => s - z.val ≤ g j
  let active (z : Fin s) := select (on z)
  let len (z : Fin s) := (active z).card
  let enum (z : Fin s) : Fin (len z) ≃ ↑(active z) := (Finset.equivFin (active z)).symm
  let mask (z : Fin s) (h : Fin (len z)) := centers (enum z h).val
  let dec (z : Fin s) (b : Fin (len z) → Bool) :=
    @decide (z.val < a ∨ ∃ h, b h = true) (Classical.propDecidable _)
  have good (X : Finset (Fin p)) (Y : Finset (Fin q)) (z : Fin s) :
      z ∈ accepted Q len mask dec X Y ↔
        z.val < a ∨ ∃ c : C, on z c ∧ Q (centers c) X Y := by
    rw [accepted, mem_select]
    change (@decide (z.val < a ∨ ∃ h, readBit Q (centers (enum z h).val) X Y = true)
      (Classical.propDecidable _)) = true ↔ _
    simp only [decide_eq_true_eq, readBit_true]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨h, hh⟩
      exact ⟨(enum z h).val, mem_select.mp (enum z h).property, hh⟩
    · rintro ⟨c, hc, hh⟩
      let c' : active z := ⟨c, mem_select.mpr hc⟩
      refine ⟨(enum z).symm c', ?_⟩
      rwa [Equiv.apply_symm_apply]
  have hseeds :
      ∀ c : C, (select fun z => on z c).card ≤
        match c with | .inl i => f i | .inr j => g j := by
    intro c
    cases c with
    | inl i =>
      let S := select fun z => on z (.inl i)
      have mem (z : S) : a ≤ z.val.val ∧ z.val.val - a < f i :=
        (mem_select (P := fun t => on t (.inl i))).mp z.property
      let toIndex (z : S) : Fin (f i) := ⟨z.val.val - a, (mem z).2⟩
      have inj : Function.Injective toIndex := by
        intro z z' h
        have he : z.val.val - a = z'.val.val - a := congrArg Fin.val h
        have hz := (mem z).1
        have hz' := (mem z').1
        exact Subtype.ext (Fin.ext (by omega))
      simpa [S] using Fintype.card_le_of_injective toIndex inj
    | inr j =>
      let S := select fun z => on z (.inr j)
      have mem (z : S) : a ≤ z.val.val ∧ s - z.val.val ≤ g j :=
        (mem_select (P := fun t => on t (.inr j))).mp z.property
      let toIndex (z : S) : Fin (g j) := ⟨s - (z.val.val + 1), by
        have hm := (mem z).2
        have hz := z.val.isLt
        omega⟩
      have inj : Function.Injective toIndex := by
        intro z z' h
        have he : s - (z.val.val + 1) = s - (z'.val.val + 1) := congrArg Fin.val h
        have hz := z.val.isLt
        have hz' := z'.val.isLt
        exact Subtype.ext (Fin.ext (by omega))
      simpa [S] using Fintype.card_le_of_injective toIndex inj
  have total : (∑ z, len z) ≤ t := by
    let S (c : C) := select fun z => on z c
    have he (z : Fin s) : active z = Finset.univ.filter (fun c => z ∈ S c) := by
      ext c
      simp [active, S, mem_select]
    calc
      _ = ∑ c : C, (S c).card := by
        unfold len
        simp only [he]
        exact (sum_card_by_seed Finset.univ S).symm
      _ ≤ ∑ c : C, (match c with | .inl i => f i | .inr j => g j) :=
        Finset.sum_le_sum fun c _ => hseeds c
      _ = (∑ i, f i) + (∑ j, g j) := by rw [Fintype.sum_sum_type]
      _ ≤ t := hcost
  refine ⟨len, mask, dec, total, fun X Y => ⟨?_, ?_⟩⟩
  · intro i hi j hj
    let m := w i j
    have hms : m ≤ s := hw i j
    have hmfg : m - a ≤ f i + g j := hfg i j
    let A := accepted Q len mask dec X Y
    let toSeed (k : Fin m) : Fin s :=
      ⟨if k.val < a + f i then k.val else s - m + k.val, by
        have hk := k.isLt
        split <;> omega⟩
    have hmem (k : Fin m) : toSeed k ∈ A := by
      apply (good X Y (toSeed k)).mpr
      have hk := k.isLt
      by_cases ha' : k.val < a
      · left
        have hf' : k.val < a + f i := by omega
        simpa only [toSeed, if_pos hf'] using ha'
      · right
        have hpositive : 0 < w i j := Nat.zero_lt_of_lt hk
        by_cases hf' : k.val < a + f i
        · refine ⟨.inl i, ?_, ?_⟩
          · change a ≤ (toSeed k).val ∧ (toSeed k).val - a < f i
            simp only [toSeed, if_pos hf']
            omega
          · exact (hcode _ _ X Y).mpr
              ⟨⟨i, hi, Finset.mem_singleton_self _⟩, ⟨j, hj, mem_select.mpr hpositive⟩⟩
        · refine ⟨.inr j, ?_, ?_⟩
          · change a ≤ (toSeed k).val ∧ s - (toSeed k).val ≤ g j
            simp only [toSeed, if_neg hf']
            omega
          · exact (hcode _ _ X Y).mpr
              ⟨⟨i, hi, mem_select.mpr hpositive⟩, ⟨j, hj, Finset.mem_singleton_self _⟩⟩
    have hinj : Function.Injective toSeed := by
      intro k k' h
      have hv := congrArg Fin.val h
      apply Fin.ext
      by_cases h₁ : k.val < a + f i <;> by_cases h₂ : k'.val < a + f i <;>
        simp only [toSeed, h₁, h₂, if_true, if_false] at hv <;> omega
    let inject (k : Fin m) : A := ⟨toSeed k, hmem k⟩
    have hinj' : Function.Injective inject := fun _ _ he =>
      hinj (congrArg Subtype.val he)
    simpa [m, A] using Fintype.card_le_of_injective inject hinj'
  · intro hz
    let A := accepted Q len mask dec X Y
    have hsmall (z : A) : z.val.val < a := by
      rcases (good X Y z.val).mp z.property with h | ⟨c, _, h⟩
      · exact h
      · exfalso
        cases c with
        | inl i =>
          have hr : rectangle {i} (select fun j => 0 < w i j) X Y :=
            (hcode _ _ X Y).mp h
          obtain ⟨⟨i', hi', hi⟩, ⟨j, hj, hwj⟩⟩ := hr
          have he := Finset.mem_singleton.mp hi
          exact (Nat.ne_of_gt ((mem_select (P := fun j => 0 < w i j)).mp hwj)) (hz i (he ▸ hi') j hj)
        | inr j =>
          have hr : rectangle (select fun i => 0 < w i j) {j} X Y :=
            (hcode _ _ X Y).mp h
          obtain ⟨⟨i, hi, hwi⟩, ⟨j', hj', hj⟩⟩ := hr
          have he := Finset.mem_singleton.mp hj
          exact (Nat.ne_of_gt ((mem_select (P := fun i => 0 < w i j)).mp hwi)) (hz i hi j (he ▸ hj'))
    let inject (z : A) : Fin a := ⟨z.val.val, hsmall z⟩
    have hinj : Function.Injective inject := by
      intro z z' he
      have hv : (inject z).val = (inject z').val := congrArg Fin.val he
      exact Subtype.ext (Fin.ext hv)
    simpa [A] using Fintype.card_le_of_injective inject hinj

private def edgeDecider (n : Nat) : DecidableEq (Edge n) := inferInstance

private def finDecider (n : Nat) : DecidableEq (Fin n) := inferInstance

private lemma with_deciders {p q n : Nat} (hp : 0 < p) (hq : 0 < q)
    (edgeEq : DecidableEq (Edge n)) (vertexEq : DecidableEq (Fin n))
    (indexL : DecidableEq (Fin p)) (indexR : DecidableEq (Fin q)) :
    letI : DecidableEq (Edge n) := edgeEq
    letI : DecidableEq (Fin n) := vertexEq
    letI : DecidableEq (Fin p) := indexL
    letI : DecidableEq (Fin q) := indexR
    ∀ (L : Fin p → Edge n) (R : Fin q → Edge n) (F K : Finset (Edge n)),
      let DL := Finset.univ.image L
      let DR := Finset.univ.image R
      let W := F ∪ (DL ∪ DR)
      let cells := fun b : Equiv.Perm (Fin n) =>
        Finset.univ.image (fun r : Fin n => (r, b r))
      let hit := fun (H : Finset (Edge n)) (X : Finset (Fin p)) (Y : Finset (Fin q)) =>
        ∃ b : Equiv.Perm (Fin n), cells b ⊆ (F ∪ (X.image L ∪ Y.image R)) ∩ H
      Function.Injective L → Function.Injective R → Disjoint DL DR →
      Disjoint F (DL ∪ DR) → K.card ≤ p + q - 2 →
      (∀ Z : Finset (Edge n), Z ⊆ W \ K → Z.Nonempty →
        Z.card < (Z.image Prod.fst).card + (Z.image Prod.snd).card) →
      (∀ i j, ∃ b : Equiv.Perm (Fin n), cells b ⊆ W ∧
        cells b ∩ DL = {L i} ∧ cells b ∩ DR = {R j}) →
      ∀ (s a t : Nat), a ≤ s → ∀ w : Fin p → Fin q → Nat,
        (∀ i j, w i j ≤ s) →
        (∀ i i' j j', i ≠ i' → j ≠ j' → 0 < w i j → 0 < w i j' →
          0 < w i' j → w i' j' = 0) →
        (works (s := s) hit a t w ↔ ∀ M : Finset (Fin p × Fin q),
          (M.image Prod.fst).card = M.card → (M.image Prod.snd).card = M.card →
            (∑ e ∈ M, (w e.1 e.2 - a)) ≤ t) := by
  have he : edgeEq = edgeDecider n := Subsingleton.elim _ _
  have hv : vertexEq = finDecider n := Subsingleton.elim _ _
  have hi : indexL = finDecider p := Subsingleton.elim _ _
  have hj : indexR = finDecider q := Subsingleton.elim _ _
  rw [he, hv, hi, hj]
  intro L R F K DL DR W cells hit hL hR hLR hF hK forest pairs s a t ha w hw hcycle
  obtain ⟨shapes, hmask⟩ := board_queries hp hq L R F K hL hR hLR hF hK forest pairs
  constructor
  · exact probes_necessary (queryHit L R F) shapes a t w hcycle
  · exact probes_sufficient (queryHit L R F)
      (fun A B => ⟨board L R F A B, hmask A B⟩) a t w ha hw

end PEqualNP.Outside.L_pcx_732

theorem PEqualNP.Outside.L_pcx_732 : (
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
    ∀ (s a t : Nat), 0 < s → a ≤ s → ∀ w : Fin p → Fin q → Nat,
      (∀ i j, w i j ≤ s) →
      (∀ i i' j j', i ≠ i' → j ≠ j' → 0 < w i j → 0 < w i j' →
        0 < w i' j → w i' j' = 0) →
      ( (∃ (len : Fin s → Nat)
           (mask : (z : Fin s) → Fin (len z) → Finset (Fin n × Fin n))
           (dec : (z : Fin s) → (Fin (len z) → Bool) → Bool),
           (∑ z : Fin s, len z) ≤ t ∧
           ∀ (X : Finset (Fin p)) (Y : Finset (Fin q)),
             let yes := (Finset.univ.filter (fun z : Fin s =>
               dec z (fun h => decide (hit (mask z h) X Y)) = true)).card
             (∀ i ∈ X, ∀ j ∈ Y, w i j ≤ yes) ∧
             ((∀ i ∈ X, ∀ j ∈ Y, w i j = 0) → yes ≤ a))
        ↔ ∀ M : Finset (Fin p × Fin q),
          (M.image Prod.fst).card = M.card → (M.image Prod.snd).card = M.card →
            (∑ e ∈ M, (w e.1 e.2 - a)) ≤ t )
) := by
  intro p q n hp hq L R F K DL DR W cells hit hL hR hLR hF _hWK hK forest pairs s a t _hs ha w hw hcycle
  exact PEqualNP.Outside.L_pcx_732.with_deciders hp hq
    (fun _ _ => Classical.propDecidable _) (fun _ _ => Classical.propDecidable _)
    (fun _ _ => Classical.propDecidable _) (fun _ _ => Classical.propDecidable _)
    L R F K hL hR hLR hF hK forest pairs s a t ha w hw hcycle
