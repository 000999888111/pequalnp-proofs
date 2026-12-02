import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_243

section Submodularity

variable {α : Type*} {F : Type*} [Field F]

noncomputable def subRank (A : Matrix α α F) (R C : Finset α) : ℕ :=
  Matrix.rank (A.submatrix (fun u : ↥R => u.val) (fun v : ↥C => v.val))

noncomputable def rowSpace (A : Matrix α α F) (R C : Finset α) : Submodule F (↥C → F) :=
  Submodule.span F (Set.range (fun u : ↥R => fun v : ↥C => A u.val v.val))

private lemma subRank_eq_finrank_rowSpace (A : Matrix α α F) (R C : Finset α) :
    subRank A R C = Module.finrank F (rowSpace A R C) := by
  unfold subRank rowSpace
  rw [← Matrix.rank_transpose]
  unfold Matrix.rank
  have h : LinearMap.range (A.submatrix (fun u : ↥R => u.val) (fun v : ↥C => v.val)).transpose.mulVecLin =
      Submodule.span F (Set.range (fun u : ↥R => fun v : ↥C => A u.val v.val)) := by
    rw [Matrix.range_mulVecLin]
    rfl
  rw [h]

private lemma subRank_transpose (A : Matrix α α F) (R C : Finset α) :
    subRank A R C = subRank A.transpose C R := by
  unfold subRank
  rw [← Matrix.rank_transpose]
  rfl

private lemma rowSpace_mono_left (A : Matrix α α F) {R₁ R₂ : Finset α} (hR : R₁ ⊆ R₂) (C : Finset α) :
    rowSpace A R₁ C ≤ rowSpace A R₂ C := by
  unfold rowSpace
  apply Submodule.span_mono
  rintro _ ⟨⟨u, hu⟩, rfl⟩
  exact ⟨⟨u, hR hu⟩, rfl⟩

private lemma rowSpace_map_restrict (A : Matrix α α F) (R : Finset α) {C₁ C₂ : Finset α} (hC : C₁ ⊆ C₂) :
    (rowSpace A R C₂).map
      (LinearMap.funLeft F F (fun v : ↥C₁ => (⟨v.val, hC v.property⟩ : ↥C₂))) =
      rowSpace A R C₁ := by
  unfold rowSpace
  rw [Submodule.map_span]
  congr 1
  ext f
  simp [Set.mem_image, Set.mem_range, LinearMap.funLeft, Function.comp_def]

private lemma subRank_block_ge (A : Matrix α α F) {R₁ R₂ C₁ C₂ : Finset α}
    (hR : R₁ ⊆ R₂) (hC : C₁ ⊆ C₂) :
    subRank A R₂ C₁ + subRank A R₁ C₂ ≤ subRank A R₂ C₂ + subRank A R₁ C₁ := by
  rw [subRank_eq_finrank_rowSpace, subRank_eq_finrank_rowSpace,
    subRank_eq_finrank_rowSpace, subRank_eq_finrank_rowSpace]
  let res : (↥C₂ → F) →ₗ[F] (↥C₁ → F) :=
    LinearMap.funLeft F F (fun v : ↥C₁ => (⟨v.val, hC v.property⟩ : ↥C₂))
  let W₁ := rowSpace A R₁ C₂
  let W₂ := rowSpace A R₂ C₂
  have hW : W₁ ≤ W₂ := rowSpace_mono_left A hR C₂
  have hmap₁ : W₁.map res = rowSpace A R₁ C₁ := rowSpace_map_restrict A R₁ hC
  have hmap₂ : W₂.map res = rowSpace A R₂ C₁ := rowSpace_map_restrict A R₂ hC
  have h1 := LinearMap.finrank_range_add_finrank_ker (res.domRestrict W₁)
  have h2 := LinearMap.finrank_range_add_finrank_ker (res.domRestrict W₂)
  have hr1 : Module.finrank F (LinearMap.range (res.domRestrict W₁)) =
      Module.finrank F (rowSpace A R₁ C₁) := by
    rw [LinearMap.range_domRestrict, hmap₁]
  have hr2 : Module.finrank F (LinearMap.range (res.domRestrict W₂)) =
      Module.finrank F (rowSpace A R₂ C₁) := by
    rw [LinearMap.range_domRestrict, hmap₂]
  have hker : Module.finrank F (LinearMap.ker (res.domRestrict W₁)) ≤
      Module.finrank F (LinearMap.ker (res.domRestrict W₂)) := by
    let inc : LinearMap.ker (res.domRestrict W₁) →ₗ[F] LinearMap.ker (res.domRestrict W₂) :=
      { toFun := fun x => ⟨⟨x.1.1, hW x.1.2⟩, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective inc := by
      intro x y hxy
      exact Subtype.ext (Subtype.ext (congrArg (fun z => z.1.1) hxy))
    exact LinearMap.finrank_le_finrank_of_injective hinj
  dsimp only [W₁, W₂] at h1 h2 hr1 hr2 hker
  rw [hr1] at h1
  rw [hr2] at h2
  omega

private lemma subRank_row_submod [DecidableEq α] (A : Matrix α α F) (R₁ R₂ C : Finset α) :
    subRank A (R₁ ∪ R₂) C + subRank A (R₁ ∩ R₂) C ≤ subRank A R₁ C + subRank A R₂ C := by
  rw [subRank_eq_finrank_rowSpace, subRank_eq_finrank_rowSpace,
    subRank_eq_finrank_rowSpace, subRank_eq_finrank_rowSpace]
  have hsup : rowSpace A (R₁ ∪ R₂) C = rowSpace A R₁ C ⊔ rowSpace A R₂ C := by
    unfold rowSpace
    rw [← Submodule.span_union]
    congr 1
    ext f
    simp only [Set.mem_range, Set.mem_union, Subtype.exists, Finset.mem_union]
    constructor
    · rintro ⟨u, hu | hu, rfl⟩
      · exact Or.inl ⟨u, hu, rfl⟩
      · exact Or.inr ⟨u, hu, rfl⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact ⟨u, Or.inl hu, rfl⟩
      · exact ⟨u, Or.inr hu, rfl⟩
  have hinf : rowSpace A (R₁ ∩ R₂) C ≤ rowSpace A R₁ C ⊓ rowSpace A R₂ C :=
    le_inf (rowSpace_mono_left A Finset.inter_subset_left C)
      (rowSpace_mono_left A Finset.inter_subset_right C)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace A R₁ C) (rowSpace A R₂ C)
  have h2 := Submodule.finrank_mono hinf
  rw [hsup]
  omega

private lemma subRank_col_submod [DecidableEq α] (A : Matrix α α F) (R C₁ C₂ : Finset α) :
    subRank A R (C₁ ∪ C₂) + subRank A R (C₁ ∩ C₂) ≤ subRank A R C₁ + subRank A R C₂ := by
  rw [subRank_transpose A R (C₁ ∪ C₂), subRank_transpose A R (C₁ ∩ C₂),
    subRank_transpose A R C₁, subRank_transpose A R C₂]
  exact subRank_row_submod A.transpose C₁ C₂ R

private lemma cutRank_submod [DecidableEq α] (A : Matrix α α F) (X T U : Finset α) :
    subRank A (T ∪ U) (X \ (T ∪ U)) + subRank A (T ∩ U) (X \ (T ∩ U)) ≤
      subRank A T (X \ T) + subRank A U (X \ U) := by
  have h1 := subRank_block_ge A (R₁ := T ∩ U) (R₂ := T) (C₁ := X \ (T ∪ U)) (C₂ := X \ T)
    Finset.inter_subset_left (Finset.sdiff_subset_sdiff (Finset.Subset.refl X) Finset.subset_union_left)
  have h2 := subRank_block_ge A (R₁ := T ∩ U) (R₂ := U) (C₁ := X \ (T ∪ U)) (C₂ := X \ U)
    Finset.inter_subset_right (Finset.sdiff_subset_sdiff (Finset.Subset.refl X) Finset.subset_union_right)
  have h3 := subRank_row_submod A T U (X \ (T ∪ U))
  have h4 := subRank_col_submod A (T ∩ U) (X \ T) (X \ U)
  have hu : (X \ T) ∪ (X \ U) = X \ (T ∩ U) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hi : (X \ T) ∩ (X \ U) = X \ (T ∪ U) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hu, hi] at h4
  omega

private lemma subRank_empty_left (A : Matrix α α F) (C : Finset α) :
    subRank A ∅ C = 0 := by
  rw [subRank_eq_finrank_rowSpace]
  have h : rowSpace A ∅ C = ⊥ := by
    unfold rowSpace
    rw [Submodule.span_eq_bot]
    rintro _ ⟨⟨u, hu⟩, _⟩
    exact False.elim (Finset.notMem_empty u hu)
  rw [h, finrank_bot]

private lemma subRank_empty_right (A : Matrix α α F) (R : Finset α) :
    subRank A R ∅ = 0 := by
  rw [subRank_transpose, subRank_empty_left]

end Submodularity

section Sorting

variable {α : Type*} [DecidableEq α]

def insertSet (S : Finset α) : List (Finset α) → List (Finset α)
  | [] => [S]
  | C :: Cs => (S ∪ C) :: insertSet (S ∩ C) Cs

def sortSets : List (Finset α) → List (Finset α)
  | [] => []
  | S :: Ss => insertSet S (sortSets Ss)

private lemma insertSet_length (S : Finset α) (Cs : List (Finset α)) :
    (insertSet S Cs).length = Cs.length + 1 := by
  induction Cs generalizing S with
  | nil => rfl
  | cons C Cs ih => simp [insertSet, ih]

private lemma sortSets_length (L : List (Finset α)) :
    (sortSets L).length = L.length := by
  induction L with
  | nil => rfl
  | cons S Ss ih => simp [sortSets, insertSet_length, ih]

private lemma insertSet_sum_le (f : Finset α → ℕ)
    (hsub : ∀ T U, f (T ∪ U) + f (T ∩ U) ≤ f T + f U)
    (S : Finset α) (Cs : List (Finset α)) :
    ((insertSet S Cs).map f).sum ≤ f S + (Cs.map f).sum := by
  induction Cs generalizing S with
  | nil => simp [insertSet]
  | cons C Cs ih =>
    simp only [insertSet, List.map_cons, List.sum_cons]
    have h1 := ih (S ∩ C)
    have h2 := hsub S C
    omega

private lemma sortSets_sum_le (f : Finset α → ℕ)
    (hsub : ∀ T U, f (T ∪ U) + f (T ∩ U) ≤ f T + f U)
    (L : List (Finset α)) :
    ((sortSets L).map f).sum ≤ (L.map f).sum := by
  induction L with
  | nil => simp [sortSets]
  | cons S Ss ih =>
    simp only [sortSets, List.map_cons, List.sum_cons]
    have h1 := insertSet_sum_le f hsub S (sortSets Ss)
    omega

private lemma insertSet_count (x : α) (S : Finset α) (Cs : List (Finset α)) :
    ((insertSet S Cs).filter (fun T => decide (x ∈ T))).length =
      (if x ∈ S then 1 else 0) + (Cs.filter (fun T => decide (x ∈ T))).length := by
  induction Cs generalizing S with
  | nil =>
    by_cases hx : x ∈ S <;> simp [insertSet, hx]
  | cons C Cs ih =>
    simp only [insertSet, List.filter_cons]
    have h := ih (S ∩ C)
    by_cases hxS : x ∈ S <;> by_cases hxC : x ∈ C <;> simp [hxS, hxC] at h ⊢ <;> omega

private lemma sortSets_count (x : α) (L : List (Finset α)) :
    ((sortSets L).filter (fun T => decide (x ∈ T))).length =
      (L.filter (fun T => decide (x ∈ T))).length := by
  induction L with
  | nil => rfl
  | cons S Ss ih =>
    simp only [sortSets, insertSet_count, ih, List.filter_cons]
    by_cases hx : x ∈ S
    · simp [hx]; omega
    · simp [hx]

private lemma insertSet_mem_subset (S : Finset α) (Cs : List (Finset α))
    (hCs : ∀ D ∈ Cs, D ⊆ C₀) (hS : S ⊆ C₀) :
    ∀ D ∈ insertSet S Cs, D ⊆ C₀ := by
  induction Cs generalizing S with
  | nil =>
    intro D hD
    simp only [insertSet, List.mem_singleton] at hD
    rwa [hD]
  | cons C Cs ih =>
    intro D hD
    simp only [insertSet, List.mem_cons] at hD
    rcases hD with rfl | hD
    · exact Finset.union_subset hS (hCs C (List.mem_cons_self ..))
    · exact ih (S ∩ C) (fun E hE => hCs E (List.mem_cons_of_mem C hE))
        (Finset.inter_subset_left.trans hS) D hD

private lemma insertSet_pairwise (S : Finset α) (Cs : List (Finset α))
    (hp : Cs.Pairwise (fun A B => B ⊆ A)) :
    (insertSet S Cs).Pairwise (fun A B => B ⊆ A) := by
  induction Cs generalizing S with
  | nil => simp [insertSet]
  | cons C Cs ih =>
    rw [List.pairwise_cons] at hp
    simp only [insertSet, List.pairwise_cons]
    refine ⟨?_, ih (S ∩ C) hp.2⟩
    intro D hD
    exact insertSet_mem_subset (S ∩ C) Cs (fun E hE => (hp.1 E hE).trans Finset.subset_union_right)
      (Finset.inter_subset_left.trans Finset.subset_union_left) D hD

private lemma sortSets_pairwise (L : List (Finset α)) :
    (sortSets L).Pairwise (fun A B => B ⊆ A) := by
  induction L with
  | nil => simp [sortSets]
  | cons S Ss ih => exact insertSet_pairwise S (sortSets Ss) ih

private lemma mem_getElem_iff_count_of_pairwise (x : α) (Ds : List (Finset α))
    (hp : Ds.Pairwise (fun A B => B ⊆ A)) (k : ℕ) (hk : k < Ds.length) :
    x ∈ Ds[k] ↔ k + 1 ≤ (Ds.filter (fun T => decide (x ∈ T))).length := by
  induction Ds generalizing k with
  | nil => simp at hk
  | cons D Ds ih =>
    rw [List.pairwise_cons] at hp
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.zero_add, List.filter_cons]
      by_cases hx : x ∈ D
      · simp [hx]
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, false_iff, Nat.not_le]
        have hzero : (Ds.filter (fun T => decide (x ∈ T))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro E hE
          simp only [decide_eq_true_eq]
          intro hxE
          exact hx (hp.1 E hE hxE)
        omega
    | succ k =>
      simp only [List.getElem_cons_succ, List.filter_cons]
      have hk' : k < Ds.length := by simpa using hk
      have hrec := ih hp.2 k hk'
      by_cases hx : x ∈ D
      · simp only [hx, decide_true, ↓reduceIte, List.length_cons]
        rw [hrec]
        omega
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hnot : x ∉ Ds[k] := fun h => hx (hp.1 Ds[k] (List.getElem_mem hk') h)
        have hlt : ¬ (k + 1 ≤ (Ds.filter (fun T => decide (x ∈ T))).length) := by
          rw [← hrec]; exact hnot
        constructor
        · intro h; exact absurd h hnot
        · intro h; omega

omit [DecidableEq α] in
private lemma elem_le_sum_map (f : Finset α → ℕ) (Ds : List (Finset α))
    (k : ℕ) (hk : k < Ds.length) :
    f Ds[k] ≤ (Ds.map f).sum := by
  induction Ds generalizing k with
  | nil => simp at hk
  | cons D Ds ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.getElem_cons_succ, List.map_cons, List.sum_cons]
      have h := ih k (by simpa using hk)
      omega

end Sorting

end PEqualNP.Outside.L_clb_243

theorem PEqualNP.Outside.L_clb_243 : ∀ (F : Type) [Field F] (N r : ℕ) (A : Matrix (Fin N → Bool) (Fin N → Bool) F) (i : Fin N), let X : Finset (Fin N → Bool) := Finset.univ.filter (fun x : Fin N → Bool => (Finset.univ.filter (fun j : Fin N => x j = true)).card = r); let lam : Finset (Fin N → Bool) → ℕ := fun T => Matrix.rank (A.submatrix (fun u : ↥T => u.val) (fun v : ↥(X \ T) => v.val)); let Xi : Fin N → Finset (Fin N → Bool) := fun j => X.filter (fun x => x j = true); lam (X \ Xi i) ≤ (Finset.univ.erase i).sum (fun j : Fin N => lam (Xi j)) ∧ ∀ M : ℕ, (∀ j : Fin N, lam (Xi j) ≤ M) → lam (X \ Xi i) ≤ (N - 1) * M := by
  intro F _ N r A i X lam Xi
  have hmain : lam (X \ Xi i) ≤ (Finset.univ.erase i).sum (fun j : Fin N => lam (Xi j)) := by
    by_cases hr0 : r = 0
    · have hXi : Xi i = ∅ := by
        ext x
        simp only [Xi, X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hcard hxi
        have hmem : i ∈ Finset.univ.filter (fun j : Fin N => x j = true) := by simp [hxi]
        have hpos : 0 < (Finset.univ.filter (fun j : Fin N => x j = true)).card :=
          Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      have hsdiff : X \ (X \ Xi i) = ∅ := by simp [hXi]
      have hlam0 : lam (X \ Xi i) = 0 := by
        change PEqualNP.Outside.L_clb_243.subRank A (X \ Xi i) (X \ (X \ Xi i)) = 0
        rw [hsdiff]
        exact PEqualNP.Outside.L_clb_243.subRank_empty_right A (X \ Xi i)
      omega
    · by_cases hrN : N ≤ r
      · have hempty : X \ Xi i = ∅ := by
          ext x
          simp only [Xi, X, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, not_and]
          intro hcard hnot
          have hsub : Finset.univ.filter (fun j : Fin N => x j = true) ⊆ Finset.univ.erase i := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
            intro hji
            subst hji
            exact hnot hcard hj
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin] at hle
          have hNpos : 0 < N := Fin.pos i
          omega
        have hlam0 : lam (X \ Xi i) = 0 := by
          change PEqualNP.Outside.L_clb_243.subRank A (X \ Xi i) (X \ (X \ Xi i)) = 0
          rw [hempty]
          exact PEqualNP.Outside.L_clb_243.subRank_empty_left A _
        omega
      · let J := (Finset.univ.erase i).toList
        let L := J.map Xi
        let Ds := PEqualNP.Outside.L_clb_243.sortSets L
        have hJlen : J.length = N - 1 := by
          simp only [J, Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_fin]
        have hDlen : Ds.length = N - 1 := by
          rw [PEqualNP.Outside.L_clb_243.sortSets_length, List.length_map, hJlen]
        have hk : r - 1 < Ds.length := by omega
        have hsub : ∀ T U, lam (T ∪ U) + lam (T ∩ U) ≤ lam T + lam U :=
          fun T U => PEqualNP.Outside.L_clb_243.cutRank_submod A X T U
        have hsum_le : (Ds.map lam).sum ≤ (L.map lam).sum :=
          PEqualNP.Outside.L_clb_243.sortSets_sum_le lam hsub L
        have hLsum : (L.map lam).sum = (Finset.univ.erase i).sum (fun j => lam (Xi j)) := by
          simp only [L, J, List.map_map]
          change (Multiset.ofList ((Finset.univ.erase i).toList.map (lam ∘ Xi))).sum = _
          rw [← Multiset.map_coe, Finset.coe_toList]
          rfl
        have hEq : X \ Xi i = Ds[r - 1] := by
          ext x
          rw [PEqualNP.Outside.L_clb_243.mem_getElem_iff_count_of_pairwise x Ds
            (PEqualNP.Outside.L_clb_243.sortSets_pairwise L) (r - 1) hk]
          rw [PEqualNP.Outside.L_clb_243.sortSets_count]
          have hcnt : (L.filter (fun T => decide (x ∈ T))).length =
              ((Finset.univ.erase i).filter (fun j => x ∈ Xi j)).card := by
            simp only [L, J, List.filter_map, List.length_map]
            have hnodup : (Finset.univ.erase i).toList.Nodup := Finset.nodup_toList _
            rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
            congr 1
            ext j
            simp [Function.comp]
          rw [hcnt, Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0)]
          by_cases hxX : x ∈ X
          · have hcard : (Finset.univ.filter (fun j : Fin N => x j = true)).card = r := by
              simpa [X] using hxX
            have hfilt : (Finset.univ.erase i).filter (fun j => x ∈ Xi j) =
                (Finset.univ.filter (fun j : Fin N => x j = true)).erase i := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, Xi, hxX]
              tauto
            rw [hfilt]
            by_cases hxi : x i = true
            · have hmem : i ∈ Finset.univ.filter (fun j : Fin N => x j = true) := by simp [hxi]
              rw [Finset.card_erase_of_mem hmem, hcard]
              have hnotmem : x ∉ X \ Xi i := by simp [Xi, hxX, hxi]
              simp only [hnotmem, false_iff]
              omega
            · have hnotmem : i ∉ Finset.univ.filter (fun j : Fin N => x j = true) := by simp [hxi]
              rw [Finset.erase_eq_of_notMem hnotmem, hcard]
              have hmem : x ∈ X \ Xi i := by simp [Xi, hxX, hxi]
              simp [hmem]
          · have hnotmem : x ∉ X \ Xi i := fun h => hxX (Finset.mem_sdiff.mp h).1
            have hfilt : (Finset.univ.erase i).filter (fun j => x ∈ Xi j) = ∅ := by
              ext j
              simp [Xi, hxX]
            rw [hfilt, Finset.card_empty]
            simp only [hnotmem, false_iff]
            omega
        have helem := PEqualNP.Outside.L_clb_243.elem_le_sum_map lam Ds (r - 1) hk
        rw [← hEq] at helem
        omega
  refine ⟨hmain, fun M hM => ?_⟩
  have hle : (Finset.univ.erase i).sum (fun j : Fin N => lam (Xi j)) ≤
      (Finset.univ.erase i).sum (fun _ : Fin N => M) :=
    Finset.sum_le_sum (fun j _ => hM j)
  have hconst : (Finset.univ.erase i).sum (fun _ : Fin N => M) = (N - 1) * M := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, smul_eq_mul]
  omega
