import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_734

private abbrev Edge (n : ℕ) := Fin n × Fin n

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
      rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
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
        ite_eq_right (noLeftBase e), ite_eq_right (left_ne_right he j), sub_zero, add_zero]
    · have he := (Finset.mem_erase.mp h).2
      rw [incidence_on_marks (hright i j) he, incidence_on_marks (hright i₀ j₀) he,
        ite_eq_right (noRightBase e), ite_eq_right (right_ne_left he i), sub_zero, zero_add]
  have hf : Function.Surjective f := by
    refine onto_of_unit_vectors (ι := C) (V := G) f ?_
    intro e
    rcases Finset.mem_union.mp e.property with h | h
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_erase.mp h).2
      obtain ⟨v, hv⟩ := goodDiff i j₀
      refine ⟨v, fun d => ?_⟩
      change v.val.val d.val = _
      rw [hv, coordinates, ite_eq_right (noRightBase d), add_zero, hi]
      simp only [Subtype.val_inj]
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_erase.mp h).2
      obtain ⟨v, hv⟩ := goodDiff i₀ j
      refine ⟨v, fun d => ?_⟩
      change v.val.val d.val = _
      rw [hv, coordinates, ite_eq_right (noLeftBase d), zero_add, hj]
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
    ∀ H, ∃ (A : Finset (Fin p)) (B : Finset (Fin q)), ∀ X Y,
      queryHit L R F H X Y ↔ rectangle A B X Y := by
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
  intro H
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

private def trace {α β : Type*} (stop : List Bool → Option Bool)
    (bit : List Bool → α → β → Bool) (x : α) (y : β) : List Nat → List Bool → List Bool
  | [], _ => []
  | _ :: ks, h =>
    if (stop h).isSome then [] else
      let b := bit h x y
      b :: trace stop bit x y ks (h ++ [b])

private lemma trace_stopped {α β : Type*} (stop : List Bool → Option Bool)
    (bit : List Bool → α → β → Bool) (x : α) (y : β) (ks : List Nat) (h : List Bool)
    (hs : (stop h).isSome = true) : trace stop bit x y ks h = [] := by
  cases ks <;> simp [trace, hs]

private lemma fold_trace {α β : Type*} (stop : List Bool → Option Bool)
    (bit : List Bool → α → β → Bool) (x : α) (y : β) (ks : List Nat) (h : List Bool) :
    ks.foldl (fun g _ => if (stop g).isSome then g else g ++ [bit g x y]) h =
      h ++ trace stop bit x y ks h := by
  induction ks generalizing h with
  | nil => simp [trace]
  | cons k ks ih =>
    by_cases hs : (stop h).isSome = true
    · simp only [List.foldl_cons, hs, ite_true, trace, List.append_nil, ih,
        trace_stopped stop bit x y ks h hs]
    · simp only [List.foldl_cons, hs, Bool.false_eq_true, ite_false, trace, ih,
        List.append_assoc, List.singleton_append]

private def score (u v k : Nat) (bs : List Bool) : Nat :=
  u ^ bs.count true * v ^ bs.count false * (u + 2*v)^(k - bs.length)

private lemma score_nil (u v k : Nat) : score u v k [] = (u + 2*v)^k := by
  simp [score]

private lemma score_cons (u v k : Nat) (b : Bool) (bs : List Bool) :
    score u v (k+1) (b :: bs) = (if b then u else v) * score u v k bs := by
  cases b <;> simp [score, pow_succ] <;> ring

private lemma leaf_bound {α β : Type*} (mate : α → β) (target : α → β → Bool)
    (T : Finset α) (u v k : Nat) (answer : Option Bool)
    (diag : ∀ x ∈ T, target x (mate x) = false)
    (sep : ∀ x ∈ T, ∀ z ∈ T, target x (mate z) = false → target z (mate x) = false → x = z)
    (correct : ∀ x ∈ T, ∀ z ∈ T, answer = some (target x (mate z))) :
    (∑ _x ∈ T, score u v k []) ≤ (u + 2*v)^k := by
  have hc : T.card ≤ 1 := Finset.card_le_one.mpr (by
    intro x hx z hz
    have hf : answer = some false := (correct x hx x hx).trans (congrArg some (diag x hx))
    exact sep x hx z hz (Option.some.inj ((correct x hx z hz).symm.trans hf))
      (Option.some.inj ((correct z hz x hx).symm.trans hf)))
  rw [score_nil, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  simpa only [one_mul] using Nat.mul_le_mul_right ((u + 2*v)^k) hc

private lemma trace_bound {α β : Type*} (stop : List Bool → Option Bool)
    (bit : List Bool → α → β → Bool) (mate : α → β) (target : α → β → Bool)
    (shape : ∀ h, ∃ (P : α → Prop) (Q : β → Prop), ∀ x y, bit h x y = true ↔ P x ∧ Q y)
    (u v : Nat) (ks : List Nat) (h : List Bool) (T : Finset α)
    (diag : ∀ x ∈ T, target x (mate x) = false)
    (sep : ∀ x ∈ T, ∀ z ∈ T, target x (mate z) = false → target z (mate x) = false → x = z)
    (correct : ∀ x ∈ T, ∀ z ∈ T,
      stop (h ++ trace stop bit x (mate z) ks h) = some (target x (mate z))) :
    (∑ x ∈ T, score u v ks.length (trace stop bit x (mate x) ks h)) ≤ (u + 2*v)^ks.length := by
  classical
  induction ks generalizing h T with
  | nil =>
    exact leaf_bound mate target T u v 0 (stop h) diag sep
      (by simpa only [trace, List.append_nil] using correct)
  | cons k ks ih =>
    by_cases hs : (stop h).isSome = true
    · simp only [trace_stopped stop bit _ _ (k :: ks) h hs] at correct ⊢
      exact leaf_bound mate target T u v _ (stop h) diag sep
        (by simpa only [List.append_nil] using correct)
    obtain ⟨P, Q, hshape⟩ := shape h

    let S := T.filter P
    let yes := S.filter (fun x => Q (mate x))
    let noRight := S.filter (fun x => ¬ Q (mate x))
    let noLeft := T.filter (fun x => ¬ P x)
    let f := fun x => score u v (k :: ks).length (trace stop bit x (mate x) (k :: ks) h)
    change (∑ x ∈ T, f x) ≤ _
    have splitOuter : (∑ x ∈ S, f x) + (∑ x ∈ noLeft, f x) = ∑ x ∈ T, f x :=
      Finset.sum_filter_add_sum_filter_not T P f
    have splitInner : (∑ x ∈ yes, f x) + (∑ x ∈ noRight, f x) = ∑ x ∈ S, f x :=
      Finset.sum_filter_add_sum_filter_not S (fun x => Q (mate x)) f
    have branch (U : Finset α) (sub : U ⊆ T) (b : Bool)
        (reply : ∀ x ∈ U, ∀ z ∈ U, bit h x (mate z) = b) :
        (∑ x ∈ U, f x) ≤ (if b then u else v) * (u + 2*v)^ks.length := by
      have recBound := ih (h ++ [b]) U
        (fun x hx => diag x (sub hx)) (fun x hx z hz => sep x (sub hx) z (sub hz))
        (by
          intro x hx z hz
          simpa only [trace, hs, Bool.false_eq_true, ite_false, reply x hx z hz, List.append_assoc,
            List.singleton_append] using correct x (sub hx) z (sub hz))
      calc
        (∑ x ∈ U, f x) = (if b then u else v) *
            (∑ x ∈ U, score u v ks.length (trace stop bit x (mate x) ks (h ++ [b]))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          simp only [f, trace, hs, Bool.false_eq_true, ite_false, reply x hx x hx, List.length_cons, score_cons]
        _ ≤ _ := Nat.mul_le_mul_left _ recBound
    have hYes := branch yes ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) true
      (fun x hx z hz => (hshape x (mate z)).mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2, (Finset.mem_filter.mp hz).2⟩)
    have hNoRight := branch noRight ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) false
      (fun x _ z hz => Bool.eq_false_iff.mpr (fun hh =>
        (Finset.mem_filter.mp hz).2 ((hshape x (mate z)).mp hh).2))
    have hNoLeft := branch noLeft (Finset.filter_subset _ _) false
      (fun x hx z _ => Bool.eq_false_iff.mpr (fun hh =>
        (Finset.mem_filter.mp hx).2 ((hshape x (mate z)).mp hh).1))
    rw [← splitOuter, ← splitInner]
    calc
      _ ≤ u * (u + 2*v)^ks.length + v * (u + 2*v)^ks.length + v * (u + 2*v)^ks.length :=
        Nat.add_le_add (Nat.add_le_add hYes hNoRight) hNoLeft
      _ = (u + 2*v)^(k :: ks).length := by simp only [List.length_cons, pow_succ]; ring

private def edgeDecider (n : Nat) : DecidableEq (Edge n) := inferInstance

private def finDecider (n : Nat) : DecidableEq (Fin n) := inferInstance

private lemma board_queries_with_deciders {p q n : Nat} (hp : 0 < p) (hq : 0 < q)
    (edgeEq : DecidableEq (Edge n)) (vertexEq : DecidableEq (Fin n)) :
    letI : DecidableEq (Edge n) := edgeEq
    letI : DecidableEq (Fin n) := vertexEq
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
      ∀ H, ∃ (A : Finset (Fin p)) (B : Finset (Fin q)), ∀ X Y,
        hit H X Y ↔ rectangle A B X Y := by
  have he : edgeEq = edgeDecider n := Subsingleton.elim _ _
  have hv : vertexEq = finDecider n := Subsingleton.elim _ _
  rw [he, hv]
  intro L R F K DL DR W cells hit hL hR hLR hF hK forest pairs
  exact board_queries hp hq L R F K hL hR hLR hF hK forest pairs

end PEqualNP.Outside.L_pcx_734

theorem PEqualNP.Outside.L_pcx_734 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
    ∀ (E : Fin p → Fin q → Prop) (d : Nat)
      (ask : List Bool → Finset (Fin n × Fin n)) (stop : List Bool → Option Bool),
      let run := fun (X : Finset (Fin p)) (Y : Finset (Fin q)) =>
        (List.range d).foldl (fun (h : List Bool) _ =>
          if (stop h).isSome then h else h ++ [decide (hit (ask h) X Y)]) []
      (∀ X Y, stop (run X Y) = some (decide (∃ i ∈ X, ∃ j ∈ Y, E i j))) →
      let nbr := fun (X : Finset (Fin p)) =>
        Finset.univ.filter (fun j => ∃ i ∈ X, E i j)
      ∀ T : Finset (Finset (Fin p)),
        (∀ X ∈ T, ∀ Z ∈ T, nbr X = nbr Z → X = Z) →
        ∀ u v : Nat,
          (∑ X ∈ T,
            let h := run X (Finset.univ \ nbr X)
            u ^ (h.count true) * v ^ (h.count false) *
              (u + 2*v)^(d-h.length)) ≤ (u + 2*v)^d) := by
  intro p q n hp hq L R F K DL DR W cells hit hL hR hLR hF _hWK hK forest pairs
    E d ask stop run correct nbr T distinct u v
  let bit := fun h X Y => @decide (hit (ask h) X Y) (Classical.propDecidable _)
  let target := fun (X : Finset (Fin p)) (Y : Finset (Fin q)) =>
    @decide (∃ i ∈ X, ∃ j ∈ Y, E i j) (Classical.propDecidable _)
  let mate := fun X => @SDiff.sdiff _
    (@Finset.instSDiff (Fin q) (fun a b => Classical.propDecidable (a = b))) Finset.univ (nbr X)
  have shapes := PEqualNP.Outside.L_pcx_734.board_queries_with_deciders hp hq
    (fun _ _ => Classical.propDecidable _) (fun _ _ => Classical.propDecidable _)
    L R F K hL hR hLR hF hK forest pairs
  have shape (h : List Bool) : ∃ (P : Finset (Fin p) → Prop) (Q : Finset (Fin q) → Prop),
      ∀ X Y, bit h X Y = true ↔ P X ∧ Q Y := by
    obtain ⟨A, B, hAB⟩ := shapes (ask h)
    refine ⟨fun X => ∃ i ∈ X, i ∈ A, fun Y => ∃ j ∈ Y, j ∈ B, ?_⟩
    intro X Y
    exact (@decide_eq_true_iff _ (Classical.propDecidable _)).trans (hAB X Y)
  have mem_nbr (X : Finset (Fin p)) (j : Fin q) : j ∈ nbr X ↔ ∃ i ∈ X, E i j := by
    simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and]
  have mem_mate (X : Finset (Fin p)) (j : Fin q) : j ∈ mate X ↔ j ∉ nbr X := by
    simp only [mate, Finset.mem_sdiff, Finset.mem_univ, true_and]
  have htarget (X : Finset (Fin p)) (Y : Finset (Fin q)) :
      target X Y = false ↔ ¬ ∃ i ∈ X, ∃ j ∈ Y, E i j := decide_eq_false_iff_not
  have diag (X : Finset (Fin p)) : target X (mate X) = false := by
    apply (htarget X _).mpr
    rintro ⟨i, hi, j, hj, he⟩
    exact (mem_mate X j).mp hj ((mem_nbr X j).mpr ⟨i, hi, he⟩)
  have subset_nbr (X Z : Finset (Fin p)) (h : target X (mate Z) = false) : nbr X ⊆ nbr Z := by
    intro j hj
    by_contra hn
    obtain ⟨i, hi, he⟩ := (mem_nbr X j).mp hj
    exact (htarget X _).mp h ⟨i, hi, j, (mem_mate Z j).mpr hn, he⟩
  have sep : ∀ X ∈ T, ∀ Z ∈ T,
      target X (mate Z) = false → target Z (mate X) = false → X = Z :=
    fun X hx Z hz hXZ hZX => distinct X hx Z hz
      (Finset.Subset.antisymm (subset_nbr X Z hXZ) (subset_nbr Z X hZX))
  have run_eq (X : Finset (Fin p)) (Y : Finset (Fin q)) :
      run X Y = PEqualNP.Outside.L_pcx_734.trace stop bit X Y (List.range d) [] := by
    change (List.range d).foldl
      (fun h _ => @ite (List Bool) ((stop h).isSome = true)
        (Classical.propDecidable _) h (h ++ [bit h X Y])) [] = _
    have step_eq :
        (fun (h : List Bool) (_ : Nat) => @ite (List Bool) ((stop h).isSome = true)
          (Classical.propDecidable _) h (h ++ [bit h X Y])) =
        (fun (h : List Bool) (_ : Nat) => @ite (List Bool) ((stop h).isSome = true)
          (instDecidableEqBool _ _) h (h ++ [bit h X Y])) := by
      funext h k
      rw [Subsingleton.elim (Classical.propDecidable _) (instDecidableEqBool _ _)]
    rw [step_eq]
    exact (PEqualNP.Outside.L_pcx_734.fold_trace stop bit X Y (List.range d) []).trans
      (List.nil_append _)
  have bound := PEqualNP.Outside.L_pcx_734.trace_bound stop bit mate target shape u v
    (List.range d) [] T (fun X _ => diag X) sep (by
      intro X _ Z _
      simpa only [List.nil_append, ← run_eq] using correct X (mate Z))
  have count_eq (b : Bool) (h : List Bool) :
      @List.count Bool (@instBEqOfDecidableEq Bool (fun a b => Classical.propDecidable (a = b))) b h =
      @List.count Bool (@instBEqOfDecidableEq Bool instDecidableEqBool) b h := by
    rw [show (fun a b : Bool => Classical.propDecidable (a = b)) = instDecidableEqBool from
      Subsingleton.elim _ _]
  simpa only [List.length_range, ← run_eq, PEqualNP.Outside.L_pcx_734.score, mate, count_eq] using bound
