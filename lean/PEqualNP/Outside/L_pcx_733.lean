import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Image
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators

namespace PEqualNP.Outside.L_pcx_733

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

private abbrev Rect (p q : Nat) := Finset (Fin p) × Finset (Fin q)

private def ask {p q : Nat} (D : Rect p q) (i : Fin p) (Y : Finset (Fin q)) : Prop :=
  i ∈ D.1 ∧ ∃ j ∈ Y, j ∈ D.2

private lemma rectangle_singleton {p q : Nat} (D : Rect p q)
    (i : Fin p) (Y : Finset (Fin q)) :
    rectangle D.1 D.2 {i} Y ↔ ask D i Y := by
  simp [rectangle, ask]

private noncomputable def bit (P : Prop) : Bool :=
  @decide P (Classical.propDecidable P)

private lemma bit_true {P : Prop} : bit P = true ↔ P :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

private lemma bit_false {P : Prop} : bit P = false ↔ ¬ P :=
  @decide_eq_false_iff_not _ (Classical.propDecidable _)

private lemma bit_congr {P Q : Prop} (h : P ↔ Q) : bit P = bit Q :=
  congrArg bit (propext h)

private noncomputable def changes {ι : Type*} [Fintype ι] (x y : ι → Bool) : Finset ι :=
  select fun h => x h ≠ y h

private lemma mem_changes {ι : Type*} [Fintype ι] {x y : ι → Bool} {h : ι} :
    h ∈ changes x y ↔ x h ≠ y h :=
  mem_select

private def queryPlan {p q a b : Nat} {M : Type*}
    (Q : M → Fin p → Finset (Fin q) → Prop)
    (E : Fin p → Fin q → Prop) (e₀ : Nat) (err : Fin p → Nat) : Prop :=
  ∃ (first : Fin a → M) (next : (Fin a → Bool) → Fin b → M)
    (dec : (Fin a → Bool) → (Fin b → Bool) → Bool),
    ∀ i Y seen,
      let u := fun h => bit (Q (first h) i Y)
      let d := (changes seen (fun h => bit (Q (next u h) i Y))).card
      ((∀ j ∈ Y, ¬ E i j) → d ≤ e₀ → dec u seen = false) ∧
      (∀ j ∈ Y, E i j → d ≤ err i → dec u seen = true)

private noncomputable def bucket {p c : Nat} (S : Finset (Fin p))
    (part : Fin p → Fin c) (v : Fin c) : Finset (Fin p) :=
  select fun i => i ∉ S ∧ part i = v

private def packing {p : Nat} (a b : Nat) (w : Fin p → Nat) : Prop :=
  ∃ S : Finset (Fin p), S.card ≤ a ∧
    ∃ part : Fin p → Fin (2 ^ (a - S.card)),
      ∀ v, (∑ i ∈ bucket S part v, w i) ≤ b

private lemma transfer {p q a b : Nat} {M N : Type*}
    {Q : M → Fin p → Finset (Fin q) → Prop}
    {Q' : N → Fin p → Finset (Fin q) → Prop} {E : Fin p → Fin q → Prop}
    {e₀ : Nat} {err : Fin p → Nat}
    (translate : ∀ m, ∃ v, ∀ i Y, Q m i Y ↔ Q' v i Y)
    (h : queryPlan (a := a) (b := b) Q E e₀ err) :
    queryPlan (a := a) (b := b) Q' E e₀ err := by
  classical
  choose t ht using translate
  obtain ⟨first, next, dec, good⟩ := h
  refine ⟨fun h => t (first h), fun u h => t (next u h), dec, ?_⟩
  intro i Y seen
  simp only [← bit_congr (ht _ _ _)]
  exact good i Y seen

private lemma overlap {ι : Type*} [Fintype ι] (x y : ι → Bool) (r s : Nat)
    (h : (changes x y).card ≤ r + s) :
    ∃ z, (changes z x).card ≤ r ∧ (changes z y).card ≤ s := by
  classical
  let D := changes x y
  obtain ⟨C, sub, hc⟩ := Finset.exists_subset_card_eq
    (s := D) (min_le_left D.card r)
  let z := fun i => if i ∈ C then y i else x i
  have hx : changes z x = C := by
    ext i
    by_cases hi : i ∈ C
    · have hd := mem_select.mp (sub hi)
      simp [changes, mem_select, z, hi, Ne.symm hd]
    · simp [changes, mem_select, z, hi]
  have hy : changes z y = D \ C := by
    ext i
    by_cases hi : i ∈ C <;> simp [changes, mem_select, z, hi, D]
  refine ⟨z, ?_, ?_⟩
  · rw [hx, hc]
    exact min_le_right _ _
  · rw [hy, Finset.card_sdiff_of_subset sub, hc]
    change D.card ≤ r + s at h
    omega

-- A reserved query has no right point left after the removals.
private lemma prune {p q a : Nat} (Q : Fin a → Rect p q) (line : Fin p → Fin q) :
    ∃ (S : Finset (Fin p)) (J : Finset (Fin a)), S.card = J.card ∧
      (∀ h ∈ J, ∀ i ∉ S, line i ∉ (Q h).2) ∧
      (∀ h i, i ∉ S → i ∈ (Q h).1 → line i ∈ (Q h).2 →
        ∃ k, k ∉ S ∧ k ≠ i ∧ line k ∈ (Q h).2) := by
  classical
  let ok : Finset (Fin p) × Finset (Fin a) → Prop := fun t =>
    t.1.card = t.2.card ∧ ∀ h ∈ t.2, ∀ i ∉ t.1, line i ∉ (Q h).2
  have nonempty : (select ok).Nonempty := by
    refine ⟨(∅, ∅), mem_select.mpr ?_⟩
    simp [ok]
  obtain ⟨⟨S, J⟩, hSJ, maximal⟩ :=
    Finset.exists_max_image (select ok) (fun t => t.1.card) nonempty
  obtain ⟨hc, hz⟩ := mem_select.mp hSJ
  refine ⟨S, J, hc, hz, ?_⟩
  intro h i hi _ hline
  by_contra noOther
  have hj : h ∉ J := fun hj => hz h hj i hi hline
  have hnew : ok (insert i S, insert h J) := by
    refine ⟨by simp [hi, hj, hc], ?_⟩
    intro t ht k hk
    have hki : k ≠ i := fun e => hk (e ▸ Finset.mem_insert_self _ _)
    have hkS : k ∉ S := fun hks => hk (Finset.mem_insert_of_mem hks)
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact fun hkr => noOther ⟨k, hkS, hki, hkr⟩
    · exact hz t ht k hkS
  have hle := maximal (insert i S, insert h J) (mem_select.mpr hnew)
  exact (Nat.not_succ_le_self S.card) (by simpa [hi, Nat.succ_eq_add_one] using hle)

private lemma private_test {p q : Nat} {S : Finset (Fin p)} {line : Fin p → Fin q}
    (inj : Function.Injective line) {i : Fin p} (hi : i ∉ S) (D : Rect p q) :
    let T := Sᶜ.image line
    (bit (ask D i (T.erase (line i))) ≠ bit (ask D i T)) ↔
      i ∈ D.1 ∧ line i ∈ D.2 ∧ ∀ k, k ∉ S → k ≠ i → line k ∉ D.2 := by
  classical
  intro T
  have hT (k : Fin p) (hk : k ∉ S) : line k ∈ T :=
    Finset.mem_image_of_mem _ (Finset.mem_compl.mpr hk)
  have mono : ask D i (T.erase (line i)) → ask D i T :=
    fun ⟨ha, j, hj, hb⟩ => ⟨ha, j, Finset.mem_of_mem_erase hj, hb⟩
  constructor
  · intro h
    have hn : ¬ ask D i (T.erase (line i)) := fun hn =>
      h ((bit_true.mpr hn).trans (bit_true.mpr (mono hn)).symm)
    have hp : ask D i T := by
      by_contra hp
      exact h ((bit_false.mpr hn).trans (bit_false.mpr hp).symm)
    obtain ⟨ha, j, hj, hb⟩ := hp
    have he : j = line i := by
      by_contra hne
      exact hn ⟨ha, j, Finset.mem_erase.mpr ⟨hne, hj⟩, hb⟩
    refine ⟨ha, he ▸ hb, fun k hk hki hb' => hn ⟨ha, line k, ?_, hb'⟩⟩
    exact Finset.mem_erase.mpr ⟨fun he' => hki (inj he'), hT k hk⟩
  · rintro ⟨ha, hb, ho⟩
    have hp : ask D i T := ⟨ha, line i, hT i hi, hb⟩
    have hn : ¬ ask D i (T.erase (line i)) := by
      rintro ⟨_, j, hj, hbj⟩
      obtain ⟨hne, hjT⟩ := Finset.mem_erase.mp hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hjT
      exact ho k (Finset.mem_compl.mp hk) (fun he => hne (congrArg line he)) hbj
    rw [bit_true.mpr hp, bit_false.mpr hn]
    decide

private lemma packing_needed {p q a b : Nat} {E : Fin p → Fin q → Prop}
    {e₀ : Nat} {err : Fin p → Nat} (line : Fin p → Fin q)
    (goodLine : ∀ i, E i (line i)) (onlyLine : ∀ i k, E k (line i) → k = i)
    (works : queryPlan (a := a) (b := b) ask E e₀ err) :
    packing a b (fun i => 1 + e₀ + err i) := by
  classical
  obtain ⟨first, next, dec, good⟩ := works
  obtain ⟨S, J, hc, used, stable⟩ := prune first line
  have hS : S.card ≤ a := by simpa [hc] using Finset.card_le_univ J
  have inj : Function.Injective line := by
    intro i k h
    exact onlyLine k i (h ▸ goodLine i)
  let T := Sᶜ.image line
  let u := fun i h => bit (ask (first h) i T)
  have zero (i : Fin p) (h : Fin a) (hh : h ∈ J) : u i h = false := by
    apply bit_false.mpr
    rintro ⟨_, j, hj, hjB⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    exact used h hh k (Finset.mem_compl.mp hk) hjB
  have same (i : Fin p) (hi : i ∉ S) :
      (fun h => bit (ask (first h) i (T.erase (line i)))) = u i := by
    funext h
    by_contra hn
    obtain ⟨hiA, hiB, noOther⟩ := (private_test inj hi (first h)).mp hn
    obtain ⟨k, hk, hne, hkB⟩ := stable h i hi hiA hiB
    exact noOther k hk hne hkB
  let C : Finset (Fin a) := Jᶜ
  let enc : (C → Bool) ≃ Fin (2 ^ (a - S.card)) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin]
    simp [C, Finset.card_compl, hc])
  let part := fun i => enc (fun h : C => u i h)
  have samePart {i k : Fin p} (h : part i = part k) : u i = u k := by
    have eq := enc.injective h
    funext t
    by_cases ht : t ∈ J
    · rw [zero i t ht, zero k t ht]
    · exact congrFun eq ⟨t, Finset.mem_compl.mpr ht⟩
  let D := fun i => changes (fun h => bit (ask (next (u i) h) i (T.erase (line i))))
    (fun h => bit (ask (next (u i) h) i T))
  have needed (i : Fin p) (hi : i ∉ S) : 1 + e₀ + err i ≤ (D i).card := by
    by_contra! tooSmall
    have hnear : (D i).card ≤ e₀ + err i := by omega
    obtain ⟨seen, hneg, hpos⟩ := overlap _ _ e₀ (err i) hnear
    have negY : ∀ j ∈ T.erase (line i), ¬ E i j := by
      intro j hj he
      obtain ⟨hne, hjT⟩ := Finset.mem_erase.mp hj
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hjT
      exact hne (congrArg line (onlyLine k i he).symm)
    have posY : line i ∈ T := Finset.mem_image_of_mem _ (Finset.mem_compl.mpr hi)
    have neg := good i (T.erase (line i)) seen
    dsimp only at neg
    rw [same i hi] at neg
    have hfalse := neg.1 negY hneg
    have htrue := (good i T seen).2 (line i) posY (goodLine i) hpos
    exact Bool.false_ne_true (hfalse.symm.trans htrue)
  refine ⟨S, hS, part, fun v => ?_⟩
  let B := bucket S part v
  have disj : (B : Set (Fin p)).PairwiseDisjoint D := by
    intro i hi k hk hne
    obtain ⟨hiS, hiv⟩ := mem_select.mp hi
    obtain ⟨hkS, hkv⟩ := mem_select.mp hk
    have hu := samePart (hiv.trans hkv.symm)
    apply Finset.disjoint_left.mpr
    intro h hh hh'
    have hd := mem_changes.mp hh
    have hd' := mem_changes.mp hh'
    obtain ⟨_, _, only⟩ := (private_test inj hiS (next (u i) h)).mp hd
    obtain ⟨_, hkr, _⟩ := (private_test inj hkS (next (u k) h)).mp hd'
    rw [hu] at only
    exact only k hkS (Ne.symm hne) hkr
  calc
    (∑ i ∈ B, (1 + e₀ + err i)) ≤ ∑ i ∈ B, (D i).card :=
      Finset.sum_le_sum fun i hi => needed i (mem_select.mp hi).1
    _ = (B.biUnion D).card := (Finset.card_biUnion disj).symm
    _ ≤ b := by simpa using Finset.card_le_univ (B.biUnion D)

private noncomputable def ones {ι : Type*} [Fintype ι] (x : ι → Bool) : Finset ι :=
  select fun h => x h = true

private lemma ones_of_zero {ι : Type*} [Fintype ι] (x : ι → Bool) :
    changes x (fun _ => false) = ones x := by
  ext h
  rw [mem_changes, ones, mem_select]
  cases x h <;> simp

private lemma robust_count {ι : Type*} [Fintype ι] (H : Finset ι)
    (seen clean : ι → Bool) (h : ∀ t ∈ H, clean t = true) :
    H.card ≤ (ones seen).card + (changes seen clean).card := by
  classical
  have sub : H ⊆ ones seen ∪ changes seen clean := by
    intro t ht
    by_cases ht' : seen t = true
    · exact Finset.mem_union_left _ (mem_select.mpr ht')
    · apply Finset.mem_union_right
      apply mem_changes.mpr
      simpa only [h t ht] using ht'
  exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

private def rowYes {p q : Nat} (E : Fin p → Fin q → Prop)
    (i : Fin p) (Y : Finset (Fin q)) : Prop :=
  ∃ j ∈ Y, E i j

private noncomputable def rowMask {p q : Nat} (E : Fin p → Fin q → Prop)
    (A : Fin p → Prop) : Rect p q :=
  (select A, select fun j => ∃ k, A k ∧ E k j)

private lemma rowMask_correct {p q : Nat} (E : Fin p → Fin q → Prop)
    (A : Fin p → Prop) (unique : ∀ i k, A i → A k → i = k)
    (i : Fin p) (Y : Finset (Fin q)) :
    ask (rowMask E A) i Y ↔ A i ∧ rowYes E i Y := by
  change i ∈ select A ∧ (∃ j ∈ Y, j ∈ select (fun j => ∃ k, A k ∧ E k j)) ↔ _
  simp only [mem_select, rowYes]
  constructor
  · rintro ⟨hi, j, hj, k, hk, he⟩
    exact ⟨hi, j, hj, unique k i hk hi ▸ he⟩
  · rintro ⟨hi, j, hj, he⟩
    exact ⟨hi, j, hj, i, hi, he⟩

set_option maxHeartbeats 350000 in
private lemma packing_enough {p q a b : Nat} {E : Fin p → Fin q → Prop}
    {e₀ : Nat} {err : Fin p → Nat}
    (packed : packing a b (fun i => 1 + e₀ + err i)) :
    queryPlan (a := a) (b := b) ask E e₀ err := by
  classical
  obtain ⟨S, hS, part, cap⟩ := packed
  let w := fun i => 1 + e₀ + err i
  let d := a - S.card
  let split : Fin a ≃ S ⊕ Fin d := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_coe]
    omega)
  let code : (Fin d → Bool) ≃ Fin (2 ^ d) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])
  let B := bucket S part
  let Slots := fun v => (i : B v) × Fin (w i.val)
  have space (v : Fin (2 ^ d)) : Fintype.card (Slots v) ≤ Fintype.card (Fin b) := by
    simp only [Slots, Fintype.card_sigma, Fintype.card_fin]
    rw [Finset.sum_coe_sort (B v) w]
    exact cap v
  let alloc := fun v => Classical.choice (Function.Embedding.nonempty_of_card_le (space v))
  let assigned := fun v (h : Fin b) (i : Fin p) =>
    ∃ z : Slots v, alloc v z = h ∧ z.1.val = i
  have unique (v : Fin (2 ^ d)) (h : Fin b) (i k : Fin p)
      (hi : assigned v h i) (hk : assigned v h k) : i = k := by
    obtain ⟨z, hz, rfl⟩ := hi
    obtain ⟨z', hz', rfl⟩ := hk
    exact congrArg (fun t : Slots v => t.1.val) ((alloc v).injective (hz.trans hz'.symm))
  let first : Fin a → Rect p q := fun h =>
    match split h with
    | Sum.inl s => rowMask E (fun i => i = s.val)
    | Sum.inr k => (select (fun i => i ∉ S ∧ code.symm (part i) k = true), Finset.univ)
  let cls : (Fin a → Bool) → Fin (2 ^ d) := fun u =>
    code (fun k => u (split.symm (Sum.inr k)))
  let next : (Fin a → Bool) → Fin b → Rect p q := fun u h =>
    rowMask E (assigned (cls u) h)
  let flagged : (Fin a → Bool) → Prop := fun u =>
    ∃ s : S, u (split.symm (Sum.inl s)) = true
  let dec := fun u (seen : Fin b → Bool) => bit (flagged u ∨ e₀ < (ones seen).card)
  refine ⟨first, next, dec, ?_⟩
  intro i Y seen
  let u := fun h => bit (ask (first h) i Y)
  let clean := fun h => bit (ask (next u h) i Y)
  have flag_at (s : S) :
      u (split.symm (Sum.inl s)) = true ↔ i = s.val ∧ rowYes E i Y := by
    rw [bit_true]
    simp only [u, first, Equiv.apply_symm_apply]
    exact rowMask_correct E _ (fun x y hx hy => hx.trans hy.symm) i Y
  have class_at (hi : i ∉ S) (pos : rowYes E i Y) : cls u = part i := by
    apply code.symm.injective
    rw [show code.symm (cls u) = (fun k => u (split.symm (Sum.inr k))) from
      code.symm_apply_apply _]
    funext k
    simp only [u, first, Equiv.apply_symm_apply]
    have poll : ask
        (select (fun t => t ∉ S ∧ code.symm (part t) k = true), Finset.univ) i Y ↔
        code.symm (part i) k = true := by
      obtain ⟨j, hj, _⟩ := pos
      simp only [ask, mem_select, hi, not_false_eq_true, true_and, Finset.mem_univ, and_true]
      refine and_iff_left ?_
      exact ⟨j, hj⟩
    rw [bit_congr poll]
    generalize code.symm (part i) k = v
    cases v
    · exact bit_false.mpr (by decide)
    · exact bit_true.mpr rfl
  have clean_at (h : Fin b) :
      clean h = true ↔ assigned (cls u) h i ∧ rowYes E i Y :=
    bit_true.trans (rowMask_correct E _ (unique (cls u) h) i Y)
  change ((_ → (changes seen clean).card ≤ e₀ → dec u seen = false) ∧
    (∀ j ∈ Y, E i j → (changes seen clean).card ≤ err i → dec u seen = true))
  constructor
  · intro neg dist
    have no : ¬ rowYes E i Y := fun ⟨j, hj, he⟩ => neg j hj he
    have unflagged : ¬ flagged u := fun ⟨s, hs⟩ => no ((flag_at s).mp hs).2
    have hz : clean = (fun _ => false) := by
      funext h
      exact Bool.eq_false_iff.mpr (fun htrue => no ((clean_at h).mp htrue).2)
    rw [hz, ones_of_zero] at dist
    exact bit_false.mpr (fun h => h.elim unflagged (Nat.not_lt_of_ge dist))
  · intro j hj he dist
    have pos : rowYes E i Y := ⟨j, hj, he⟩
    apply bit_true.mpr
    by_cases hi : i ∈ S
    · exact Or.inl ⟨⟨i, hi⟩, (flag_at ⟨i, hi⟩).mpr ⟨rfl, pos⟩⟩
    · right
      have hv := class_at hi pos
      let v := part i
      have hiB : i ∈ B v := mem_select.mpr ⟨hi, rfl⟩
      let emb : Fin (w i) ↪ Fin b :=
        ⟨fun t => alloc v ⟨⟨i, hiB⟩, t⟩,
          fun _ _ h => by
            have hz := (alloc v).injective h
            cases hz
            rfl⟩
      let H := Finset.univ.map emb
      have hH : H.card = w i := by simp [H]
      have goodH (h : Fin b) (hh : h ∈ H) : clean h = true := by
        obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hh
        apply (clean_at _).mpr
        refine ⟨?_, pos⟩
        rw [hv]
        exact ⟨⟨⟨i, hiB⟩, t⟩, rfl, rfl⟩
      have enough := robust_count H seen clean goodH
      rw [hH] at enough
      change 1 + e₀ + err i ≤ _ at enough
      omega

private def edgeDecider (n : Nat) : DecidableEq (Edge n) := inferInstance

private def finDecider (n : Nat) : DecidableEq (Fin n) := inferInstance

private lemma with_deciders {p q n : Nat} (hp : 0 < p) (hq : 0 < q)
    (edgeEq : DecidableEq (Edge n)) (vertexEq : DecidableEq (Fin n)) :
    letI : DecidableEq (Edge n) := edgeEq
    letI : DecidableEq (Fin n) := vertexEq
    ∀ (L : Fin p → Edge n) (R : Fin q → Edge n) (F K : Finset (Edge n)),
      let DL := Finset.univ.image L
      let DR := Finset.univ.image R
      let W := F ∪ (DL ∪ DR)
      let cells := fun t : Equiv.Perm (Fin n) => Finset.univ.image (fun r : Fin n => (r, t r))
      let hit := fun (H : Finset (Edge n)) (X : Finset (Fin p)) (Y : Finset (Fin q)) =>
        ∃ t : Equiv.Perm (Fin n), cells t ⊆ (F ∪ (X.image L ∪ Y.image R)) ∩ H
      Function.Injective L → Function.Injective R → Disjoint DL DR →
      Disjoint F (DL ∪ DR) → K ⊆ W → K.card ≤ p + q - 2 →
      (∀ Z : Finset (Edge n), Z ⊆ W \ K → Z.Nonempty →
        Z.card < (Z.image Prod.fst).card + (Z.image Prod.snd).card) →
      (∀ i j, ∃ t : Equiv.Perm (Fin n), cells t ⊆ W ∧
        cells t ∩ DL = {L i} ∧ cells t ∩ DR = {R j}) →
      ∀ (E : Fin p → Fin q → Prop) (a b e₀ : Nat) (err : Fin p → Nat),
        (∀ i, ∃ j, E i j ∧ ∀ i', E i' j → i' = i) →
        (queryPlan (a := a) (b := b) (fun H i Y => hit H {i} Y) E e₀ err ↔
          packing a b (fun i => 1 + e₀ + err i)) := by
  have he : edgeEq = edgeDecider n := Subsingleton.elim _ _
  have hv : vertexEq = finDecider n := Subsingleton.elim _ _
  rw [he, hv]
  intro L R F K DL DR W cells hit hL hR hLR hF _ hK forest pairs E a b e₀ err privateLines
  obtain ⟨shape, realize⟩ := board_queries hp hq L R F K hL hR hLR hF hK forest pairs
  have forward (H : Finset (Edge n)) :
      ∃ D : Rect p q, ∀ i Y, hit H {i} Y ↔ ask D i Y := by
    obtain ⟨A, B, hs⟩ := shape H
    exact ⟨(A, B), fun i Y => (hs {i} Y).trans (rectangle_singleton (A, B) i Y)⟩
  have backward (D : Rect p q) :
      ∃ H, ∀ i Y, ask D i Y ↔ hit H {i} Y :=
    ⟨board L R F D.1 D.2, fun i Y =>
      ((realize D.1 D.2 {i} Y).trans (rectangle_singleton D i Y)).symm⟩
  constructor
  · intro works
    choose line lineYes lineOnly using privateLines
    exact packing_needed line lineYes lineOnly (transfer forward works)
  · intro packed
    exact transfer backward (packing_enough packed)

end PEqualNP.Outside.L_pcx_733

theorem PEqualNP.Outside.L_pcx_733 : (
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
    ∀ (E : Fin p → Fin q → Prop) (a b e₀ : Nat) (err : Fin p → Nat),
      let fits : Prop :=
        ∃ (first : Fin a → Finset (Fin n × Fin n))
          (next : (Fin a → Bool) → Fin b → Finset (Fin n × Fin n))
          (dec : (Fin a → Bool) → (Fin b → Bool) → Bool),
          ∀ (i : Fin p) (Y : Finset (Fin q)) (seen : Fin b → Bool),
            let u := fun h => decide (hit (first h) {i} Y)
            let dist := (Finset.univ.filter (fun h => seen h ≠
              decide (hit (next u h) {i} Y))).card
            ((∀ j ∈ Y, ¬ E i j) → dist ≤ e₀ → dec u seen = false) ∧
            (∀ j ∈ Y, E i j → dist ≤ err i → dec u seen = true)
      (∀ i, ∃ j, E i j ∧ ∀ i', E i' j → i' = i) →
      (fits ↔ ∃ S : Finset (Fin p), S.card ≤ a ∧
        ∃ part : Fin p → Fin (2^(a-S.card)),
          ∀ v, (∑ i ∈ Finset.univ.filter (fun i => i ∉ S ∧ part i = v),
            (1 + e₀ + err i)) ≤ b)
) := by
  intro p q n hp hq L R F K DL DR W cells hit hL hR hLR hF hWK hK forest pairs E a b e₀ err fits lines
  exact PEqualNP.Outside.L_pcx_733.with_deciders hp hq
    (fun _ _ => Classical.propDecidable _) (fun _ _ => Classical.propDecidable _)
    L R F K hL hR hLR hF hWK hK forest pairs E a b e₀ err lines
