import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_57313_aux

abbrev F := ZMod 2
abbrev Idx := Fin 2 × Fin 2

def hits2 (H : Matrix Idx Idx F) : Prop :=
  ∃ U : Finset (Fin 2), U.Nonempty ∧
    (∑ J ∈ ((Finset.univ : Finset Idx).powerset.filter (fun J => J.image Prod.fst = U)),
      Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0

lemma zmod2_add_self (a : F) : a + a = 0 := by revert a; decide
lemma zmod2_neg (a : F) : -a = a := by revert a; decide
lemma zmod2_eq_zero_or_one (a : F) : a = 0 ∨ a = 1 := by revert a; decide

section MatrixFormula

def detI2 (A : Matrix (Fin 2) (Fin 2) F) : F :=
  Matrix.det (1 + A)

def detI4 (H : Matrix Idx Idx F) : F :=
  Matrix.det (1 + H)

def blk0 (H : Matrix Idx Idx F) : Matrix (Fin 2) (Fin 2) F :=
  fun i j => H (0, i) (0, j)

def blk1 (H : Matrix Idx Idx F) : Matrix (Fin 2) (Fin 2) F :=
  fun i j => H (1, i) (1, j)

lemma det_submatrix_eq_sum_perm {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n F) :
    Matrix.det M = ∑ σ : Equiv.Perm n, ∏ i : n, M (σ i) i := by
  rw [Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp [zmod2_neg]

lemma sum_principal_minors_eq_det_one_add {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n F) :
    (∑ J ∈ (Finset.univ : Finset n).powerset,
      Matrix.det (Matrix.submatrix M (fun i : ↥J => i.val) (fun j : ↥J => j.val))) =
    Matrix.det (1 + M) := by
  rw [det_submatrix_eq_sum_perm]
  have hexp : ∀ σ : Equiv.Perm n,
      (∏ i : n, (1 + M) (σ i) i) =
      ∑ J ∈ (Finset.univ : Finset n).powerset,
        (∏ i ∈ J, M (σ i) i) * (∏ i ∈ Finset.univ \ J, (1 : Matrix n n F) (σ i) i) := by
    intro σ
    have h1 : (∏ i : n, (1 + M) (σ i) i) = ∏ i ∈ (Finset.univ : Finset n), (M (σ i) i + (1 : Matrix n n F) (σ i) i) := by
      apply Finset.prod_congr rfl; intro i _; simp [add_comm]
    rw [h1, Finset.prod_add]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  rw [det_submatrix_eq_sum_perm]
  have hfix : ∀ σ : Equiv.Perm n,
      (∏ i ∈ Finset.univ \ J, (1 : Matrix n n F) (σ i) i) =
      if ∀ i, i ∉ J → σ i = i then 1 else 0 := by
    intro σ
    split_ifs with h
    · apply Finset.prod_eq_one
      intro i hi
      have hni : i ∉ J := (Finset.mem_sdiff.mp hi).2
      simp [Matrix.one_apply, h i hni]
    · push Not at h
      rcases h with ⟨i, hni, hne⟩
      apply Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hni⟩)
      simp [Matrix.one_apply, hne]
  simp_rw [hfix]
  have hflt : (∑ σ : Equiv.Perm n, (∏ i ∈ J, M (σ i) i) * if ∀ i, i ∉ J → σ i = i then 1 else 0) =
      ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm n)).filter (fun σ => ∀ i, i ∉ J → σ i = i),
        ∏ i ∈ J, M (σ i) i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro σ _; split_ifs <;> simp
  rw [hflt]
  refine Finset.sum_nbij (fun τ : Equiv.Perm ↥J =>
    ({ toFun := fun (i : n) => if hi : i ∈ J then (τ ⟨i, hi⟩).val else i
       invFun := fun (i : n) => if hi : i ∈ J then (τ.symm ⟨i, hi⟩).val else i
       left_inv := fun (i : n) => by
         by_cases hi : i ∈ J
         · simp [hi, (τ ⟨i, hi⟩).2]
         · simp [hi]
       right_inv := fun (i : n) => by
         by_cases hi : i ∈ J
         · simp [hi, (τ.symm ⟨i, hi⟩).2]
         · simp [hi] } : Equiv.Perm n)) ?_ ?_ ?_ ?_
  · intro τ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i hi => by simp [hi]⟩
  · intro τ1 _ τ2 _ heq
    ext ⟨i, hi⟩
    have := congrArg (fun σ : Equiv.Perm n => σ i) heq
    simpa [hi] using this
  · intro σ hσ
    have hfixσ : ∀ i, i ∉ J → σ i = i := (Finset.mem_filter.mp hσ).2
    have hmemJ : ∀ i, i ∈ J → σ i ∈ J := by
      intro i hi
      by_contra hni
      have h1 := hfixσ (σ i) hni
      have h2 : σ i = i := σ.injective h1
      rw [h2] at hni
      exact hni hi
    have hmemJ_symm : ∀ i, i ∈ J → σ.symm i ∈ J := by
      intro i hi
      by_contra hni
      have h1 := hfixσ (σ.symm i) hni
      rw [σ.apply_symm_apply] at h1
      rw [← h1] at hni
      exact hni hi
    let τ : Equiv.Perm ↥J :=
      { toFun := fun x => ⟨σ x.val, hmemJ x.val x.2⟩
        invFun := fun x => ⟨σ.symm x.val, hmemJ_symm x.val x.2⟩
        left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.val)
        right_inv := fun x => Subtype.ext (σ.apply_symm_apply x.val) }
    refine ⟨τ, Finset.mem_univ _, ?_⟩
    ext i
    by_cases hi : i ∈ J
    · simp [τ, hi]
    · simp [hi, hfixσ i hi]
  · intro τ _
    rw [← Finset.prod_attach J]
    apply Finset.prod_congr rfl
    intro x _
    simp [x.2]

lemma hits2_iff_det (H : Matrix Idx Idx F) :
    hits2 H ↔ detI2 (blk0 H) ≠ 1 ∨ detI2 (blk1 H) ≠ 1 ∨ detI4 H ≠ 1 := by
  let S : Finset (Fin 2) → F := fun U =>
    ∑ J ∈ ((Finset.univ : Finset Idx).powerset.filter (fun J => J.image Prod.fst = U)),
      Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))
  have hS0 : S {0} = detI2 (blk0 H) + 1 := by
    have hdet := sum_principal_minors_eq_det_one_add (blk0 H)
    have hsplit : (∑ J ∈ (Finset.univ : Finset (Fin 2)).powerset,
        Matrix.det (Matrix.submatrix (blk0 H) (fun i : ↥J => i.val) (fun j : ↥J => j.val))) =
        1 + ∑ J ∈ (Finset.univ : Finset (Fin 2)).powerset.erase ∅,
        Matrix.det (Matrix.submatrix (blk0 H) (fun i : ↥J => i.val) (fun j : ↥J => j.val)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
      simp
    have hbij : (∑ J ∈ (Finset.univ : Finset (Fin 2)).powerset.erase ∅,
        Matrix.det (Matrix.submatrix (blk0 H) (fun i : ↥J => i.val) (fun j : ↥J => j.val))) = S {0} := by
      refine Finset.sum_nbij (fun J : Finset (Fin 2) => J.image (fun j => ((0 : Fin 2), j))) ?_ ?_ ?_ ?_
      · intro J hJ
        rcases Finset.mem_erase.mp hJ with ⟨hne, _⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        ext a
        simp only [Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, j⟩, ⟨_, _, heq⟩, rfl⟩; exact (congrArg Prod.fst heq).symm
        · rintro rfl
          rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨j, hj⟩
          exact ⟨(0, j), ⟨j, hj, rfl⟩, rfl⟩
      · intro J1 _ J2 _ heq
        ext j
        have := Finset.ext_iff.mp heq (0, j)
        simpa using this
      · intro K hK
        rcases Finset.mem_filter.mp hK with ⟨_, him⟩
        let J : Finset (Fin 2) := K.image Prod.snd
        have hJne : J ≠ ∅ := by
          intro h0
          have h0in : (0 : Fin 2) ∈ K.image Prod.fst := by rw [him]; simp
          rcases Finset.mem_image.mp h0in with ⟨p, hpK, _⟩
          have : p.2 ∈ J := Finset.mem_image.mpr ⟨p, hpK, rfl⟩
          rw [h0] at this; exact absurd this (Finset.notMem_empty _)
        refine ⟨J, Finset.mem_erase.mpr ⟨hJne, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, ?_⟩
        ext ⟨a, b⟩
        simp only [J, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨⟨a', b'⟩, hpK, rfl⟩, heq⟩
          have ha' : a' = 0 := by
            have : a' ∈ K.image Prod.fst := Finset.mem_image.mpr ⟨(a', b'), hpK, rfl⟩
            rw [him, Finset.mem_singleton] at this; exact this
          have h1 : (0, b') = (a, b) := heq
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          rwa [← ha']
        · intro hpK
          have ha : a = 0 := by
            have : a ∈ K.image Prod.fst := Finset.mem_image.mpr ⟨(a, b), hpK, rfl⟩
            rw [him, Finset.mem_singleton] at this; exact this
          subst ha
          exact ⟨b, ⟨(0, b), hpK, rfl⟩, rfl⟩
      · intro J _
        let e : ↥J ≃ ↥(J.image (fun j => ((0 : Fin 2), j))) :=
          { toFun := fun x => ⟨(0, x.val), Finset.mem_image.mpr ⟨x.val, x.2, rfl⟩⟩
            invFun := fun y => ⟨y.val.2, by
              rcases Finset.mem_image.mp y.2 with ⟨j, hj, heq⟩
              rw [← congrArg Prod.snd heq]; exact hj⟩
            left_inv := fun _ => rfl
            right_inv := fun y => by
              apply Subtype.ext
              rcases Finset.mem_image.mp y.2 with ⟨j, _, heq⟩
              dsimp only
              rw [← heq] }
        have hsub : Matrix.submatrix (blk0 H) (fun i : ↥J => i.val) (fun j : ↥J => j.val) =
            Matrix.submatrix (Matrix.submatrix H (fun i : ↥(J.image (fun j => ((0 : Fin 2), j))) => i.val)
              (fun j : ↥(J.image (fun j => ((0 : Fin 2), j))) => j.val)) e e := by
          ext x y; rfl
        rw [hsub, Matrix.det_submatrix_equiv_self]
    have h1 : detI2 (blk0 H) = 1 + S {0} := by
      dsimp only [detI2]; rw [← hdet, hsplit, hbij]
    rw [h1, add_comm 1 (S {0}), add_assoc, zmod2_add_self, add_zero]
  have hS1 : S {1} = detI2 (blk1 H) + 1 := by
    have hdet := sum_principal_minors_eq_det_one_add (blk1 H)
    have hsplit : (∑ J ∈ (Finset.univ : Finset (Fin 2)).powerset,
        Matrix.det (Matrix.submatrix (blk1 H) (fun i : ↥J => i.val) (fun j : ↥J => j.val))) =
        1 + ∑ J ∈ (Finset.univ : Finset (Fin 2)).powerset.erase ∅,
        Matrix.det (Matrix.submatrix (blk1 H) (fun i : ↥J => i.val) (fun j : ↥J => j.val)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
      simp
    have hbij : (∑ J ∈ (Finset.univ : Finset (Fin 2)).powerset.erase ∅,
        Matrix.det (Matrix.submatrix (blk1 H) (fun i : ↥J => i.val) (fun j : ↥J => j.val))) = S {1} := by
      refine Finset.sum_nbij (fun J : Finset (Fin 2) => J.image (fun j => ((1 : Fin 2), j))) ?_ ?_ ?_ ?_
      · intro J hJ
        rcases Finset.mem_erase.mp hJ with ⟨hne, _⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        ext a
        simp only [Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, j⟩, ⟨_, _, heq⟩, rfl⟩; exact (congrArg Prod.fst heq).symm
        · rintro rfl
          rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨j, hj⟩
          exact ⟨(1, j), ⟨j, hj, rfl⟩, rfl⟩
      · intro J1 _ J2 _ heq
        ext j
        have := Finset.ext_iff.mp heq (1, j)
        simpa using this
      · intro K hK
        rcases Finset.mem_filter.mp hK with ⟨_, him⟩
        let J : Finset (Fin 2) := K.image Prod.snd
        have hJne : J ≠ ∅ := by
          intro h0
          have h1in : (1 : Fin 2) ∈ K.image Prod.fst := by rw [him]; simp
          rcases Finset.mem_image.mp h1in with ⟨p, hpK, _⟩
          have : p.2 ∈ J := Finset.mem_image.mpr ⟨p, hpK, rfl⟩
          rw [h0] at this; exact absurd this (Finset.notMem_empty _)
        refine ⟨J, Finset.mem_erase.mpr ⟨hJne, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, ?_⟩
        ext ⟨a, b⟩
        simp only [J, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨⟨a', b'⟩, hpK, rfl⟩, heq⟩
          have ha' : a' = 1 := by
            have : a' ∈ K.image Prod.fst := Finset.mem_image.mpr ⟨(a', b'), hpK, rfl⟩
            rw [him, Finset.mem_singleton] at this; exact this
          have h1 : (1, b') = (a, b) := heq
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          rwa [← ha']
        · intro hpK
          have ha : a = 1 := by
            have : a ∈ K.image Prod.fst := Finset.mem_image.mpr ⟨(a, b), hpK, rfl⟩
            rw [him, Finset.mem_singleton] at this; exact this
          subst ha
          exact ⟨b, ⟨(1, b), hpK, rfl⟩, rfl⟩
      · intro J _
        let e : ↥J ≃ ↥(J.image (fun j => ((1 : Fin 2), j))) :=
          { toFun := fun x => ⟨(1, x.val), Finset.mem_image.mpr ⟨x.val, x.2, rfl⟩⟩
            invFun := fun y => ⟨y.val.2, by
              rcases Finset.mem_image.mp y.2 with ⟨j, hj, heq⟩
              rw [← congrArg Prod.snd heq]; exact hj⟩
            left_inv := fun _ => rfl
            right_inv := fun y => by
              apply Subtype.ext
              rcases Finset.mem_image.mp y.2 with ⟨j, _, heq⟩
              dsimp only
              rw [← heq] }
        have hsub : Matrix.submatrix (blk1 H) (fun i : ↥J => i.val) (fun j : ↥J => j.val) =
            Matrix.submatrix (Matrix.submatrix H (fun i : ↥(J.image (fun j => ((1 : Fin 2), j))) => i.val)
              (fun j : ↥(J.image (fun j => ((1 : Fin 2), j))) => j.val)) e e := by
          ext x y; rfl
        rw [hsub, Matrix.det_submatrix_equiv_self]
    have h1 : detI2 (blk1 H) = 1 + S {1} := by
      dsimp only [detI2]; rw [← hdet, hsplit, hbij]
    rw [h1, add_comm 1 (S {1}), add_assoc, zmod2_add_self, add_zero]
  have hStot : S ∅ + S {0} + S {1} + S {0, 1} = detI4 H := by
    have hdet := sum_principal_minors_eq_det_one_add H
    rw [show detI4 H = Matrix.det (1 + H) from rfl, ← hdet]
    have hpart : (Finset.univ : Finset Idx).powerset =
        (Finset.univ : Finset (Finset (Fin 2))).biUnion (fun U =>
          (Finset.univ : Finset Idx).powerset.filter (fun J => J.image Prod.fst = U)) := by
      ext J; simp
    have hpw : ((Finset.univ : Finset (Finset (Fin 2))) : Set (Finset (Fin 2))).PairwiseDisjoint
        (fun U => (Finset.univ : Finset Idx).powerset.filter (fun J => J.image Prod.fst = U)) := by
      intro U1 _ U2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro J h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
    conv_rhs => rw [hpart, Finset.sum_biUnion hpw, huniv]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only [S]
    ring
  have hSempty : S ∅ = 1 := by
    have hflt : (Finset.univ : Finset Idx).powerset.filter (fun J => J.image Prod.fst = ∅) = {∅} := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.image_eq_empty, Finset.mem_singleton]
    dsimp only [S]
    rw [hflt, Finset.sum_singleton]
    exact Matrix.det_isEmpty
  have hS01 : S {0, 1} = 1 + S {0} + S {1} + detI4 H := by
    rw [hSempty] at hStot
    have h := congrArg (fun x => x + (1 + S {0} + S {1})) hStot
    have h0 : 1 + S {0} + S {1} + S {0, 1} + (1 + S {0} + S {1}) = S {0, 1} := by
      calc 1 + S {0} + S {1} + S {0, 1} + (1 + S {0} + S {1})
          = S {0, 1} + ((1 + S {0} + S {1}) + (1 + S {0} + S {1})) := by ring
        _ = S {0, 1} + 0 := by rw [zmod2_add_self]
        _ = S {0, 1} := add_zero _
    rw [h0] at h
    rw [h]; ring
  have hUcases : ∀ U : Finset (Fin 2), U.Nonempty → U = {0} ∨ U = {1} ∨ U = {0, 1} := by
    decide
  constructor
  · rintro ⟨U, hUne, hSU⟩
    rcases hUcases U hUne with rfl | rfl | rfl
    · left; intro h1; change S {0} ≠ 0 at hSU; rw [hS0, h1, zmod2_add_self] at hSU; exact hSU rfl
    · right; left; intro h1; change S {1} ≠ 0 at hSU; rw [hS1, h1, zmod2_add_self] at hSU; exact hSU rfl
    · by_cases h0 : detI2 (blk0 H) = 1
      · by_cases h1 : detI2 (blk1 H) = 1
        · right; right; intro h4
          change S {0, 1} ≠ 0 at hSU
          rw [hS01, hS0, hS1, h0, h1, h4] at hSU
          exact hSU (by decide)
        · right; left; exact h1
      · left; exact h0
  · rintro (h0 | h1 | h4)
    · refine ⟨{0}, by decide, ?_⟩
      change S {0} ≠ 0
      rw [hS0]
      rcases zmod2_eq_zero_or_one (detI2 (blk0 H)) with hz | ho
      · rw [hz]; decide
      · exact absurd ho h0
    · refine ⟨{1}, by decide, ?_⟩
      change S {1} ≠ 0
      rw [hS1]
      rcases zmod2_eq_zero_or_one (detI2 (blk1 H)) with hz | ho
      · rw [hz]; decide
      · exact absurd ho h1
    · by_cases h0' : detI2 (blk0 H) = 1
      · by_cases h1' : detI2 (blk1 H) = 1
        · refine ⟨{0, 1}, by decide, ?_⟩
          change S {0, 1} ≠ 0
          rw [hS01, hS0, hS1, h0', h1']
          rcases zmod2_eq_zero_or_one (detI4 H) with hz | ho
          · rw [hz]; decide
          · exact absurd ho h4
        · refine ⟨{1}, by decide, ?_⟩
          change S {1} ≠ 0
          rw [hS1]
          rcases zmod2_eq_zero_or_one (detI2 (blk1 H)) with hz | ho
          · rw [hz]; decide
          · exact absurd ho h1'
      · refine ⟨{0}, by decide, ?_⟩
        change S {0} ≠ 0
        rw [hS0]
        rcases zmod2_eq_zero_or_one (detI2 (blk0 H)) with hz | ho
        · rw [hz]; decide
        · exact absurd ho h0'

end MatrixFormula

section ChevalleyNine

lemma sum_prod_option_eq_zero {m : ℕ} (hm : m < 9) (f : Fin m → Option (Fin 9))
    (coeff : Fin m → F) :
    (∑ x : Fin 9 → F, ∏ r : Fin m, match f r with | none => coeff r | some i => coeff r * x i) = 0 := by
  let used : Finset (Fin 9) := Finset.univ.biUnion (fun r : Fin m =>
    match f r with | none => ∅ | some i => {i})
  have hcard : used.card ≤ m := by
    calc used.card
        ≤ ∑ r : Fin m, (match f r with | none => (∅ : Finset (Fin 9)) | some i => {i}).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin m, 1 := by
          apply Finset.sum_le_sum; intro r _; cases f r <;> simp
      _ = m := by simp
  have hne_univ : used ≠ Finset.univ := by
    intro h
    have h9 : (Finset.univ : Finset (Fin 9)).card = 9 := by simp
    rw [h, h9] at hcard
    omega
  have hmiss : ∃ j : Fin 9, j ∉ used := by
    by_contra hall
    push Not at hall
    exact hne_univ (Finset.eq_univ_of_forall hall)
  rcases hmiss with ⟨j, hj⟩
  have hj_unused : ∀ r : Fin m, f r ≠ some j := by
    intro r heq
    apply hj
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, by simp [heq]⟩
  let g : (Fin 9 → F) → F := fun x => ∏ r : Fin m, match f r with | none => coeff r | some i => coeff r * x i
  have hinv : ∀ x : Fin 9 → F, g (x + Pi.single j 1) = g x := by
    intro x
    dsimp only [g]
    apply Finset.prod_congr rfl
    intro r _
    cases hfr : f r with
    | none => rfl
    | some i =>
      have hne : i ≠ j := fun h => hj_unused r (h ▸ hfr)
      simp [Pi.add_apply, Pi.single_apply, hne]
  let S0 : Finset (Fin 9 → F) := Finset.univ.filter (fun x => x j = 0)
  let S1 : Finset (Fin 9 → F) := Finset.univ.filter (fun x => x j = 1)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro x h0 h1
    have h0' := (Finset.mem_filter.mp h0).2
    have h1' := (Finset.mem_filter.mp h1).2
    rw [h0'] at h1'
    exact absurd h1' (by decide)
  have hunion : S0 ∪ S1 = Finset.univ := by
    ext x
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact zmod2_eq_zero_or_one (x j)
  have hsum_eq : ∑ x ∈ S0, g x = ∑ x ∈ S1, g x := by
    refine Finset.sum_nbij (fun x => x + Pi.single j 1) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hx0 := (Finset.mem_filter.mp hx).2
      simp [Pi.add_apply, Pi.single_eq_same, hx0]
    · intro x1 _ x2 _ heq
      exact add_right_cancel heq
    · intro y hy
      refine ⟨y + Pi.single j 1, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hy1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
        simp [Pi.add_apply, Pi.single_eq_same, hy1, zmod2_add_self]
      · ext i; simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
    · intro x _; exact (hinv x).symm
  change ∑ x ∈ Finset.univ, g x = 0
  rw [← hunion, Finset.sum_union hdisj, hsum_eq, zmod2_add_self]

lemma sum_prod_affine_eq_zero {m : ℕ} (hm : m < 9) (c : Fin m → F) (a : Fin m → Fin 9 → F) :
    (∑ x : Fin 9 → F, ∏ r : Fin m, (c r + ∑ i : Fin 9, a r i * x i)) = 0 := by
  let term : Fin m → Option (Fin 9) → (Fin 9 → F) → F := fun r o x =>
    match o with | none => c r | some i => a r i * x i
  have hterm : ∀ (r : Fin m) (x : Fin 9 → F),
      c r + ∑ i : Fin 9, a r i * x i = ∑ o : Option (Fin 9), term r o x := by
    intro r x
    rw [Fintype.sum_option]
  simp_rw [hterm]
  simp_rw [Fintype.prod_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro f _
  let coeff : Fin m → F := fun r => match f r with | none => c r | some i => a r i
  have hmatch : ∀ x : Fin 9 → F, (∏ r : Fin m, term r (f r) x) =
      ∏ r : Fin m, match f r with | none => coeff r | some i => coeff r * x i := by
    intro x
    apply Finset.prod_congr rfl
    intro r _
    dsimp only [term, coeff]
    cases f r <;> rfl
  simp_rw [hmatch]
  exact sum_prod_option_eq_zero hm f coeff

lemma exists_blind_in_nine_space (Hlin : (Fin 9 → F) →ₗ[F] Matrix Idx Idx F) :
    ∃ x : Fin 9 → F, x ≠ 0 ∧ ¬ hits2 (Hlin x) := by
  let P : (Fin 9 → F) → F := fun x =>
    detI2 (blk0 (Hlin x)) * detI2 (blk1 (Hlin x)) * detI4 (Hlin x)
  have hsum0 : ∑ x : Fin 9 → F, P x = 0 := by
    dsimp only [P, detI2, detI4]
    have hprod_eq : ∀ x : Fin 9 → F,
        Matrix.det (1 + blk0 (Hlin x)) * Matrix.det (1 + blk1 (Hlin x)) * Matrix.det (1 + Hlin x) =
        ∑ σ1 : Equiv.Perm (Fin 2), ∑ σ2 : Equiv.Perm (Fin 2), ∑ σ3 : Equiv.Perm Idx,
          (∏ i : Fin 2, (1 + blk0 (Hlin x)) (σ1 i) i) *
          (∏ i : Fin 2, (1 + blk1 (Hlin x)) (σ2 i) i) *
          (∏ i : Idx, (1 + Hlin x) (σ3 i) i) := by
      intro x
      rw [det_submatrix_eq_sum_perm, det_submatrix_eq_sum_perm, det_submatrix_eq_sum_perm]
      let A : Equiv.Perm (Fin 2) → F := fun σ1 => ∏ i : Fin 2, (1 + blk0 (Hlin x)) (σ1 i) i
      let B : Equiv.Perm (Fin 2) → F := fun σ2 => ∏ i : Fin 2, (1 + blk1 (Hlin x)) (σ2 i) i
      let C : Equiv.Perm Idx → F := fun σ3 => ∏ i : Idx, (1 + Hlin x) (σ3 i) i
      change (∑ σ1, A σ1) * (∑ σ2, B σ2) * (∑ σ3, C σ3) = ∑ σ1, ∑ σ2, ∑ σ3, A σ1 * B σ2 * C σ3
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun σ1 _ => ?_)
      rw [show A σ1 * ∑ σ2, B σ2 = ∑ σ2, A σ1 * B σ2 from Finset.mul_sum _ _ _, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun σ2 _ => Finset.mul_sum _ _ _)
    simp_rw [hprod_eq]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro σ1 _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro σ2 _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro σ3 _
    let idxMap : Fin 4 → Idx := ![((0 : Fin 2), (0 : Fin 2)), (0, 1), (1, 0), (1, 1)]
    let e4 : Fin 4 ≃ Idx :=
      { toFun := idxMap
        invFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> rfl }
    let c8 : Fin 8 → F := ![
      (1 : Matrix (Fin 2) (Fin 2) F) (σ1 0) 0,
      (1 : Matrix (Fin 2) (Fin 2) F) (σ1 1) 1,
      (1 : Matrix (Fin 2) (Fin 2) F) (σ2 0) 0,
      (1 : Matrix (Fin 2) (Fin 2) F) (σ2 1) 1,
      (1 : Matrix Idx Idx F) (σ3 (e4 0)) (e4 0),
      (1 : Matrix Idx Idx F) (σ3 (e4 1)) (e4 1),
      (1 : Matrix Idx Idx F) (σ3 (e4 2)) (e4 2),
      (1 : Matrix Idx Idx F) (σ3 (e4 3)) (e4 3)]
    let a8 : Fin 8 → Fin 9 → F := ![
      fun i => blk0 (Hlin (Pi.single i 1)) (σ1 0) 0,
      fun i => blk0 (Hlin (Pi.single i 1)) (σ1 1) 1,
      fun i => blk1 (Hlin (Pi.single i 1)) (σ2 0) 0,
      fun i => blk1 (Hlin (Pi.single i 1)) (σ2 1) 1,
      fun i => Hlin (Pi.single i 1) (σ3 (e4 0)) (e4 0),
      fun i => Hlin (Pi.single i 1) (σ3 (e4 1)) (e4 1),
      fun i => Hlin (Pi.single i 1) (σ3 (e4 2)) (e4 2),
      fun i => Hlin (Pi.single i 1) (σ3 (e4 3)) (e4 3)]
    have hlin_entry : ∀ (x : Fin 9 → F) (p q : Idx),
        Hlin x p q = ∑ i : Fin 9, Hlin (Pi.single i 1) p q * x i := by
      intro x p q
      have hx : x = ∑ i : Fin 9, x i • Pi.single i (1 : F) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum, Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
    have hmatch' : ∀ x : Fin 9 → F,
        (∏ i : Fin 2, (1 + blk0 (Hlin x)) (σ1 i) i) *
        (∏ i : Fin 2, (1 + blk1 (Hlin x)) (σ2 i) i) *
        (∏ i : Idx, (1 + Hlin x) (σ3 i) i) =
        ∏ r : Fin 8, (c8 r + ∑ i : Fin 9, a8 r i * x i) := by
      intro x
      have h4 : (∏ i : Idx, (1 + Hlin x) (σ3 i) i) =
          ∏ j : Fin 4, (1 + Hlin x) (σ3 (e4 j)) (e4 j) :=
        (Equiv.prod_comp e4 (fun i : Idx => (1 + Hlin x) (σ3 i) i)).symm
      rw [h4, Fin.prod_univ_eight, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_four]
      have hf : ∀ (p q : Idx), (1 + Hlin x) p q = (1 : Matrix Idx Idx F) p q + ∑ i : Fin 9, Hlin (Pi.single i 1) p q * x i := by
        intro p q; rw [Matrix.add_apply, hlin_entry x p q]
      have hb0 : ∀ (p q : Fin 2), (1 + blk0 (Hlin x)) p q = (1 : Matrix (Fin 2) (Fin 2) F) p q + ∑ i : Fin 9, blk0 (Hlin (Pi.single i 1)) p q * x i := by
        intro p q; rw [Matrix.add_apply]; dsimp only [blk0]; rw [hlin_entry x]
      have hb1 : ∀ (p q : Fin 2), (1 + blk1 (Hlin x)) p q = (1 : Matrix (Fin 2) (Fin 2) F) p q + ∑ i : Fin 9, blk1 (Hlin (Pi.single i 1)) p q * x i := by
        intro p q; rw [Matrix.add_apply]; dsimp only [blk1]; rw [hlin_entry x]
      rw [hb0, hb0, hb1, hb1, hf, hf, hf, hf]
      dsimp only [c8, a8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    simp_rw [hmatch']
    exact sum_prod_affine_eq_zero (by omega) c8 a8
  have hP0 : P 0 = 1 := by
    dsimp only [P, detI2, detI4]
    have hb0 : blk0 (0 : Matrix Idx Idx F) = 0 := rfl
    have hb1 : blk1 (0 : Matrix Idx Idx F) = 0 := rfl
    simp [map_zero, hb0, hb1]
  by_contra hnone
  push Not at hnone
  have hP_nz : ∀ x : Fin 9 → F, x ≠ 0 → P x = 0 := by
    intro x hx
    have hhit := hnone x hx
    rw [hits2_iff_det] at hhit
    dsimp only [P]
    rcases hhit with h0 | h1 | h4
    · rcases zmod2_eq_zero_or_one (detI2 (blk0 (Hlin x))) with hz | ho
      · rw [hz]; simp
      · exact absurd ho h0
    · rcases zmod2_eq_zero_or_one (detI2 (blk1 (Hlin x))) with hz | ho
      · rw [hz]; simp
      · exact absurd ho h1
    · rcases zmod2_eq_zero_or_one (detI4 (Hlin x)) with hz | ho
      · rw [hz]; simp
      · exact absurd ho h4
  have hsum1 : ∑ x : Fin 9 → F, P x = 1 := by
    rw [Finset.sum_eq_single (0 : Fin 9 → F)]
    · exact hP0
    · intro x _ hx; exact hP_nz x hx
    · intro h; exact absurd (Finset.mem_univ 0) h
  rw [hsum1] at hsum0
  exact absurd hsum0 (by decide)

end ChevalleyNine

section GF9Witness

noncomputable def gf9Poly : Polynomial F := Polynomial.X ^ 9 + Polynomial.X ^ 4 + 1

noncomputable def polyOfNat (n : ℕ) : Polynomial F :=
  ∑ i ∈ Finset.range 10, if n.testBit i then Polynomial.X ^ i else 0

def polyMulNat (a b : ℕ) : ℕ :=
  (List.range 10).foldl (fun acc i => if b.testBit i then acc ^^^ (a <<< i) else acc) 0

def gf9StepX (a : ℕ) : ℕ :=
  let s := a <<< 1
  if s.testBit 9 then s ^^^ 0x211 else s

def gf9MulAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, a, b =>
    let rest := gf9MulAux n (gf9StepX a) (b >>> 1)
    if b % 2 = 1 then rest ^^^ a else rest

def gf9Mul (a b : Fin 512) : Fin 512 :=
  ⟨gf9MulAux 9 a.val b.val % 512, Nat.mod_lt _ (by omega)⟩

def par9 (n : ℕ) : Bool :=
  (List.range 9).foldl (fun acc i => xor acc (n.testBit i)) false

def uWit : Fin 4 → Fin 512 := ![⟨1, by omega⟩, ⟨122, by omega⟩, ⟨491, by omega⟩, ⟨499, by omega⟩]
def fWit : Fin 4 → ℕ := ![39, 171, 407, 241]

def witEntry (y : Fin 512) (i j : Fin 4) : Bool :=
  par9 (fWit i &&& (gf9Mul y (uWit j)).val)

def detI2Bool (a00 a01 a10 a11 : Bool) : Bool :=
  xor ((!(a00)) && (!(a11))) (a01 && a10)

def m2Bool (g : Fin 4 → Fin 4 → Bool) (r1 r2 c1 c2 : Fin 4) : Bool :=
  xor (g r1 c1 && g r2 c2) (g r1 c2 && g r2 c1)

def detI4Bool (h : Fin 4 → Fin 4 → Bool) : Bool :=
  let g : Fin 4 → Fin 4 → Bool := fun i j => if i = j then !(h i j) else h i j
  xor (xor (xor (m2Bool g 0 1 0 1 && m2Bool g 2 3 2 3)
                (m2Bool g 0 1 0 2 && m2Bool g 2 3 1 3))
           (xor (m2Bool g 0 1 0 3 && m2Bool g 2 3 1 2)
                (m2Bool g 0 1 1 2 && m2Bool g 2 3 0 3)))
      (xor (m2Bool g 0 1 1 3 && m2Bool g 2 3 0 2)
           (m2Bool g 0 1 2 3 && m2Bool g 2 3 0 1))

def witHitsBool (y : Fin 512) : Bool :=
  let h := witEntry y
  (!(detI2Bool (h 0 0) (h 0 1) (h 1 0) (h 1 1))) ||
  (!(detI2Bool (h 2 2) (h 2 3) (h 3 2) (h 3 3))) ||
  (!(detI4Bool h))

lemma witHitsBool_grid :
    ∀ (hi : Fin 16) (lo : Fin 32),
      hi.val * 32 + lo.val ≠ 0 → hi.val * 32 + lo.val ≠ 285 →
      witHitsBool ⟨hi.val * 32 + lo.val, by omega⟩ = true := by
  decide

lemma witHitsBool_all : ∀ y : Fin 512, y.val ≠ 0 → y.val ≠ 285 → witHitsBool y = true := by
  intro y hy0 hy285
  have heq : y = ⟨(y.val / 32) * 32 + (y.val % 32), by omega⟩ := by
    apply Fin.ext; dsimp only; omega
  rw [heq]
  exact witHitsBool_grid ⟨y.val / 32, by omega⟩ ⟨y.val % 32, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)

lemma gf9Poly_irred_grid :
    ∀ (a : Fin 32) (bhi : Fin 16) (blo : Fin 32),
      a.val ≥ 2 → bhi.val * 32 + blo.val ≥ 2 →
      polyMulNat a.val (bhi.val * 32 + blo.val) ≠ 0x211 := by
  decide

lemma gf9Poly_irred_check :
    ∀ a : Fin 32, a.val ≥ 2 → ∀ b : Fin 512, b.val ≥ 2 → polyMulNat a.val b.val ≠ 0x211 := by
  intro a ha b hb
  have hbeq : b.val = (b.val / 32) * 32 + (b.val % 32) := by omega
  rw [hbeq]
  exact gf9Poly_irred_grid a ⟨b.val / 32, by omega⟩ ⟨b.val % 32, by omega⟩ ha (by dsimp only; omega)

lemma testBit_add_two_pow {a n i : ℕ} (ha : a < 2 ^ n) :
    (a + 2 ^ n).testBit i = if i = n then true else a.testBit i := by
  by_cases hin : i = n
  · subst hin
    rw [if_pos rfl, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hdiv : (a + 2 ^ i) / 2 ^ i = 1 := by
      rw [Nat.add_div_right _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))),
        Nat.div_eq_of_lt ha]
    rw [hdiv]; rfl
  · rw [if_neg hin]
    by_cases hlt : i < n
    · rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have h2n : 2 ^ n = 2 ^ (n - i) * 2 ^ i := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hdiv : (a + 2 ^ n) / 2 ^ i = a / 2 ^ i + 2 ^ (n - i) := by
        rw [h2n, Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num)))]
      rw [hdiv]
      have heven : 2 ∣ 2 ^ (n - i) := dvd_pow_self 2 (by omega)
      rcases heven with ⟨k, hk⟩
      rw [hk, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod,
        Nat.add_mul_mod_self_left]
    · have hgt : n + 1 ≤ i := by omega
      have h1 : (a + 2 ^ n).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by rw [pow_succ]; omega : a + 2 ^ n < 2 ^ (n + 1))
          (Nat.pow_le_pow_right (by norm_num : 0 < 2) hgt))
      have h2 : a.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)))
      rw [h1, h2]

lemma gf9Poly_natDegree : gf9Poly.natDegree = 9 := by
  dsimp only [gf9Poly]
  have h1 : (Polynomial.X ^ 4 + 1 : Polynomial F).natDegree ≤ 4 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    simp
  have h2 : (Polynomial.X ^ 9 : Polynomial F).natDegree = 9 := Polynomial.natDegree_X_pow 9
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h2]

lemma gf9Poly_monic : gf9Poly.Monic := by
  dsimp only [gf9Poly]
  have h1 : (Polynomial.X ^ 4 + 1 : Polynomial F).natDegree < (Polynomial.X ^ 9 : Polynomial F).natDegree := by
    have ha : (Polynomial.X ^ 4 + 1 : Polynomial F).natDegree ≤ 4 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) ?_
      simp
    rw [Polynomial.natDegree_X_pow]
    omega
  rw [add_assoc]
  exact (Polynomial.monic_X_pow 9).add_of_left (Polynomial.degree_lt_degree h1)

lemma nat_of_poly_bound (p : Polynomial F) (hd : p.natDegree < 10) :
    ∃ n : ℕ, n < 2 ^ (p.natDegree + 1) ∧ p = polyOfNat n := by
  let n : ℕ := ∑ i ∈ Finset.range (p.natDegree + 1), if p.coeff i = 1 then 2 ^ i else 0
  have hsum2 : ∀ m : ℕ, (∑ j ∈ Finset.range m, 2 ^ j) + 1 = 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ s ihs =>
      rw [Finset.sum_range_succ]
      have : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [pow_succ]; ring
      omega
  have hn_lt : n < 2 ^ (p.natDegree + 1) := by
    have hle : n ≤ ∑ i ∈ Finset.range (p.natDegree + 1), 2 ^ i := by
      apply Finset.sum_le_sum; intro i _; split_ifs
      · exact le_refl _
      · exact Nat.zero_le _
    have := hsum2 (p.natDegree + 1)
    omega
  have hbit : ∀ i : ℕ, n.testBit i = decide (i < p.natDegree + 1 ∧ p.coeff i = 1) := by
    intro i
    have hrec : ∀ (k : ℕ) (f : ℕ → Bool),
        (∑ j ∈ Finset.range k, if f j then 2 ^ j else 0).testBit i =
          if i < k then f i else false := by
      intro k f
      induction k with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ]
        have hlt : (∑ j ∈ Finset.range m, if f j then 2 ^ j else 0) < 2 ^ m := by
          have h1 : (∑ j ∈ Finset.range m, if f j then 2 ^ j else 0) ≤ ∑ j ∈ Finset.range m, 2 ^ j := by
            apply Finset.sum_le_sum; intro j _; split_ifs
            · exact le_refl _
            · exact Nat.zero_le _
          have := hsum2 m
          omega
        by_cases hfm : f m = true
        · simp only [hfm, ↓reduceIte]
          rw [testBit_add_two_pow hlt]
          by_cases him : i = m
          · subst him; simp [hfm]
          · simp only [him, ↓reduceIte, ihm]
            by_cases hltm : i < m
            · have : i < m + 1 := by omega
              simp [hltm, this]
            · have : ¬ i < m + 1 := by omega
              simp [hltm, this]
        · simp only [hfm, Bool.false_eq_true, ↓reduceIte, add_zero, ihm]
          by_cases hltm : i < m
          · have : i < m + 1 := by omega
            simp [hltm, this]
          · by_cases him : i = m
            · subst him; simp [hfm]
            · have : ¬ i < m + 1 := by omega
              simp [hltm, this]
    have := hrec (p.natDegree + 1) (fun j => decide (p.coeff j = 1))
    simp only [decide_eq_true_eq] at this
    dsimp only [n]
    rw [this]
    split_ifs with hi
    · simp [hi]
    · simp [hi]
  refine ⟨n, hn_lt, ?_⟩
  ext i
  have hsum_coeff : (polyOfNat n).coeff i =
      ∑ j ∈ Finset.range 10, (if n.testBit j then (Polynomial.X ^ j : Polynomial F) else 0).coeff i := by
    dsimp only [polyOfNat]
    simpa using map_sum (Polynomial.lcoeff F i) (fun j => if n.testBit j then (Polynomial.X ^ j : Polynomial F) else 0) (Finset.range 10)
  rw [hsum_coeff]
  by_cases hi : i < 10
  · rw [Finset.sum_eq_single i]
    · rw [hbit i]
      by_cases h1 : i < p.natDegree + 1 ∧ p.coeff i = 1
      · simp [h1, Polynomial.coeff_X_pow]
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, Polynomial.coeff_zero]
        by_cases hlt : i < p.natDegree + 1
        · rcases zmod2_eq_zero_or_one (p.coeff i) with hz | ho
          · exact hz
          · exact absurd ⟨hlt, ho⟩ h1
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · intro j _ hne
      split_ifs <;> simp [Polynomial.coeff_X_pow, Ne.symm hne]
    · intro h'; exact absurd (Finset.mem_range.mpr hi) h'
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have hjlt := Finset.mem_range.mp hj
    split_ifs <;> simp [Polynomial.coeff_X_pow, show i ≠ j by omega]

lemma polyOfNat_polyMulNat (a b : ℕ) (ha : a < 32) (hb : b < 512) :
    polyOfNat a * polyOfNat b = ∑ i ∈ Finset.range 14,
      if (polyMulNat a b).testBit i then Polynomial.X ^ i else 0 := by
  have ha5 : ∀ i ≥ 5, a.testBit i = false := fun i hi =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (by have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hi; norm_num at this; exact this))
  have hb9 : ∀ i ≥ 9, b.testBit i = false := fun i hi =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (by have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hi; norm_num at this; exact this))
  have hfold : ∀ (k : ℕ) (acc : ℕ) (c : ℕ),
      ((List.range k).foldl (fun acc i => if b.testBit i then acc ^^^ (a <<< i) else acc) acc).testBit c =
      xor (acc.testBit c)
        ((List.range k).foldl (fun p i => xor p (b.testBit i && (i ≤ c && a.testBit (c - i)))) false) := by
    intro k
    induction k with
    | zero => intro acc c; simp
    | succ m ih =>
      intro acc c
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hbm : b.testBit m = true
      · simp only [hbm, ↓reduceIte, Bool.true_and, Nat.testBit_xor, Nat.testBit_shiftLeft, ih acc c]
        by_cases hmc : m ≤ c
        · simp [hmc]
        · simp [hmc]
      · simp only [hbm, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.xor_false, ih acc c]
  have hlist_sum : ∀ (n : ℕ) (f : ℕ → Bool),
      (if (List.range n).foldl (fun p i => xor p (f i)) false then (1 : F) else 0) =
      ∑ i ∈ Finset.range n, if f i then (1 : F) else 0 := by
    intro n f
    induction n with
    | zero => simp
    | succ s ihs =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, ← ihs]
      cases (List.range s).foldl (fun p i => xor p (f i)) false <;> cases f s <;> decide
  have hbit_sum : ∀ c : ℕ, (if (polyMulNat a b).testBit c then (1 : F) else 0) =
      ∑ k ∈ Finset.range 10, if (b.testBit k && (k ≤ c && a.testBit (c - k))) then (1 : F) else 0 := by
    intro c
    dsimp only [polyMulNat]
    simp only [hfold 10 0 c, Nat.zero_testBit, Bool.false_xor]
    exact hlist_sum 10 _
  have hcoeff_prod : ∀ c : ℕ, (polyOfNat a * polyOfNat b).coeff c =
      if (polyMulNat a b).testBit c then 1 else 0 := by
    intro c
    rw [mul_comm, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (polyOfNat b).coeff i * (polyOfNat a).coeff j) c]
    simp_rw [mul_comm ((polyOfNat b).coeff _)]
    have hcoeff_of : ∀ (n k : ℕ), k < 10 → (polyOfNat n).coeff k = if n.testBit k then 1 else 0 := by
      intro n k hk
      rw [show (polyOfNat n).coeff k = ∑ j ∈ Finset.range 10,
        (if n.testBit j then (Polynomial.X ^ j : Polynomial F) else 0).coeff k from by
        dsimp only [polyOfNat]
        simpa using map_sum (Polynomial.lcoeff F k) (fun j => if n.testBit j then (Polynomial.X ^ j : Polynomial F) else 0) (Finset.range 10)]
      rw [Finset.sum_eq_single k]
      · split_ifs <;> simp [Polynomial.coeff_X_pow]
      · intro j _ hne; split_ifs <;> simp [Polynomial.coeff_X_pow, Ne.symm hne]
      · intro h'; exact absurd (Finset.mem_range.mpr hk) h'
    have hcoeff_ge : ∀ (n k : ℕ), 10 ≤ k → (polyOfNat n).coeff k = 0 := by
      intro n k hk
      rw [show (polyOfNat n).coeff k = ∑ j ∈ Finset.range 10,
        (if n.testBit j then (Polynomial.X ^ j : Polynomial F) else 0).coeff k from by
        dsimp only [polyOfNat]
        simpa using map_sum (Polynomial.lcoeff F k) (fun j => if n.testBit j then (Polynomial.X ^ j : Polynomial F) else 0) (Finset.range 10)]
      apply Finset.sum_eq_zero; intro j hj
      have hjlt := Finset.mem_range.mp hj
      split_ifs <;> simp [Polynomial.coeff_X_pow, show k ≠ j by omega]
    rw [hbit_sum c]
    have hterm_eq : ∀ k : ℕ, k ≤ c → (polyOfNat a).coeff (c - k) * (polyOfNat b).coeff k =
        if (b.testBit k && (k ≤ c && a.testBit (c - k))) then (1 : F) else 0 := by
      intro k hkc
      by_cases hk10 : k < 10
      · by_cases hck10 : c - k < 10
        · rw [hcoeff_of a (c - k) hck10, hcoeff_of b k hk10]
          simp only [hkc, decide_true, Bool.true_and]
          cases b.testBit k <;> cases a.testBit (c - k) <;> simp
        · rw [hcoeff_ge a (c - k) (by omega), zero_mul]
          have ha0 : a.testBit (c - k) = false := ha5 (c - k) (by omega)
          simp [hkc, ha0]
      · rw [hcoeff_ge b k (by omega), mul_zero]
        have hb0 : b.testBit k = false := hb9 k (by omega)
        simp [hkc, hb0]
    have h1 : (∑ k ∈ Finset.range (c + 1), (polyOfNat a).coeff (c - k) * (polyOfNat b).coeff k) =
        ∑ k ∈ Finset.range (max (c + 1) 10),
          if (b.testBit k && (k ≤ c && a.testBit (c - k))) then (1 : F) else 0 := by
      rw [← Finset.sum_subset (Finset.range_mono (le_max_left (c + 1) 10))]
      · apply Finset.sum_congr rfl; intro k hk
        have hkc : k ≤ c := by have := Finset.mem_range.mp hk; omega
        exact hterm_eq k hkc
      · intro k _ hknot
        have hkc : ¬ k ≤ c := by simp only [Finset.mem_range] at hknot; omega
        simp [hkc]
    have h2 : (∑ k ∈ Finset.range 10, if (b.testBit k && (k ≤ c && a.testBit (c - k))) then (1 : F) else 0) =
        ∑ k ∈ Finset.range (max (c + 1) 10),
          if (b.testBit k && (k ≤ c && a.testBit (c - k))) then (1 : F) else 0 := by
      rw [← Finset.sum_subset (Finset.range_mono (le_max_right (c + 1) 10))]
      intro k _ hknot
      have hk10 : 10 ≤ k := by simp only [Finset.mem_range] at hknot; omega
      have hb0 : b.testBit k = false := hb9 k (by omega)
      simp [hb0]
    exact h1.trans h2.symm
  ext c
  rw [hcoeff_prod c]
  rw [show (∑ i ∈ Finset.range 14, if (polyMulNat a b).testBit i then (Polynomial.X ^ i : Polynomial F) else 0).coeff c =
    ∑ i ∈ Finset.range 14, (if (polyMulNat a b).testBit i then (Polynomial.X ^ i : Polynomial F) else 0).coeff c from by
    simpa using map_sum (Polynomial.lcoeff F c) (fun i => if (polyMulNat a b).testBit i then (Polynomial.X ^ i : Polynomial F) else 0) (Finset.range 14)]
  by_cases hc : c < 14
  · rw [Finset.sum_eq_single c]
    · split_ifs <;> simp [Polynomial.coeff_X_pow]
    · intro j _ hne; split_ifs <;> simp [Polynomial.coeff_X_pow, Ne.symm hne]
    · intro h'; exact absurd (Finset.mem_range.mpr hc) h'
  · have h0 : (if (polyMulNat a b).testBit c then (1 : F) else 0) = 0 := by
      rw [hbit_sum c]
      apply Finset.sum_eq_zero
      intro k hk
      have hk10 := Finset.mem_range.mp hk
      by_cases hkc : k ≤ c
      · by_cases hk9 : k < 9
        · have hck : c - k ≥ 5 := by omega
          simp [ha5 (c - k) hck]
        · simp [hb9 k (by omega)]
      · simp [hkc]
    rw [h0]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have hjlt := Finset.mem_range.mp hj
    split_ifs <;> simp [Polynomial.coeff_X_pow, show c ≠ j by omega]

lemma gf9Poly_irreducible : Irreducible gf9Poly := by
  have hdeg : gf9Poly.natDegree = 9 := gf9Poly_natDegree
  have hne0 : gf9Poly ≠ 0 := gf9Poly_monic.ne_zero
  have hnotu : ¬ IsUnit gf9Poly := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnotu, ?_⟩
  intro p q hpq
  by_contra hnu
  push Not at hnu
  rcases hnu with ⟨hnp, hnq⟩
  have hp0 : p ≠ 0 := fun h => hne0 (by rw [hpq, h, zero_mul])
  have hq0 : q ≠ 0 := fun h => hne0 (by rw [hpq, h, mul_zero])
  have hpdeg : 1 ≤ p.natDegree := by
    by_contra h0
    have hd0 : p.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hp0 hnp
    exact hnp (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using hp0)))
  have hqdeg : 1 ≤ q.natDegree := by
    by_contra h0
    have hd0 : q.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hq0 hnq
    exact hnq (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using hq0)))
  have hsum_deg : p.natDegree + q.natDegree = 9 := by
    rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg]
  have hcheck : ∀ (r s : Polynomial F), r * s = gf9Poly → 1 ≤ r.natDegree → r.natDegree ≤ 4 →
      1 ≤ s.natDegree → s.natDegree ≤ 8 → False := by
    intro r s hrs hr1 hr4 hs1 hs8
    obtain ⟨a, ha_lt, rfl⟩ := nat_of_poly_bound r (by omega)
    obtain ⟨b, hb_lt, rfl⟩ := nat_of_poly_bound s (by omega)
    have ha32 : a < 32 := lt_of_lt_of_le ha_lt
      (by have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show (polyOfNat a).natDegree + 1 ≤ 5 by omega); norm_num at this; exact this)
    have hb512 : b < 512 := lt_of_lt_of_le hb_lt
      (by have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show (polyOfNat b).natDegree + 1 ≤ 9 by omega); norm_num at this; exact this)
    have ha2 : 2 ≤ a := by
      by_contra hlt
      have : a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl
      · have : polyOfNat 0 = 0 := by simp [polyOfNat]
        rw [this] at hr1; simp at hr1
      · have : polyOfNat 1 = 1 := by
          simp only [polyOfNat]
          rw [Finset.sum_eq_single 0]
          · simp
          · intro j _ hne
            have h1j : (1 : ℕ).testBit j = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)))
            simp [h1j]
          · intro h; simp at h
        rw [this] at hr1; simp at hr1
    have hb2 : 2 ≤ b := by
      by_contra hlt
      have : b = 0 ∨ b = 1 := by omega
      rcases this with rfl | rfl
      · have : polyOfNat 0 = 0 := by simp [polyOfNat]
        rw [this] at hs1; simp at hs1
      · have : polyOfNat 1 = 1 := by
          simp only [polyOfNat]
          rw [Finset.sum_eq_single 0]
          · simp
          · intro j _ hne
            have h1j : (1 : ℕ).testBit j = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)))
            simp [h1j]
          · intro h; simp at h
        rw [this] at hs1; simp at hs1
    have hmul := polyOfNat_polyMulNat a b ha32 hb512
    rw [hrs] at hmul
    have hbit_eq : ∀ i < 14, (polyMulNat a b).testBit i = (0x211 : ℕ).testBit i := by
      intro i hi
      have hc := congrArg (fun P : Polynomial F => P.coeff i) hmul
      rw [show (∑ j ∈ Finset.range 14, if (polyMulNat a b).testBit j then (Polynomial.X ^ j : Polynomial F) else 0).coeff i =
        ∑ j ∈ Finset.range 14, (if (polyMulNat a b).testBit j then (Polynomial.X ^ j : Polynomial F) else 0).coeff i from by
        simpa using map_sum (Polynomial.lcoeff F i) (fun j => if (polyMulNat a b).testBit j then (Polynomial.X ^ j : Polynomial F) else 0) (Finset.range 14)] at hc
      rw [Finset.sum_eq_single i] at hc
      · have hgf : gf9Poly.coeff i = if (0x211 : ℕ).testBit i then 1 else 0 := by
          dsimp only [gf9Poly]
          simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
          interval_cases i <;> decide
        rw [hgf] at hc
        cases h1 : (polyMulNat a b).testBit i <;> cases h2 : (0x211 : ℕ).testBit i <;> simp [h1, h2] at hc ⊢
      · intro j _ hne; split_ifs <;> simp [Polynomial.coeff_X_pow, Ne.symm hne]
      · intro h'; exact absurd (Finset.mem_range.mpr hi) h'
    have hlt16384 : polyMulNat a b < 16384 := by
      have hfold_lt : ∀ k acc, acc < 16384 →
          (List.range k).foldl (fun acc i => if b.testBit i then acc ^^^ (a <<< i) else acc) acc < 16384 := by
        intro k
        induction k with
        | zero => intro acc h; exact h
        | succ m ih =>
          intro acc hacc
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have h1 := ih acc hacc
          by_cases hbm : b.testBit m = true
          · simp only [hbm, ↓reduceIte]
            by_cases hm9 : m < 9
            · have hsh : a <<< m < 16384 := by
                rw [Nat.shiftLeft_eq]
                have h2m : 2 ^ m ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)
                have : a * 2 ^ m < 32 * 2 ^ 8 := by
                  calc a * 2 ^ m < 32 * 2 ^ m := Nat.mul_lt_mul_of_pos_right ha32 (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num)))
                    _ ≤ 32 * 2 ^ 8 := Nat.mul_le_mul_left 32 h2m
                omega
              exact Nat.xor_lt_two_pow (n := 14) h1 hsh
            · exfalso
              have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb512 (by have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 9 ≤ m by omega); norm_num at this; exact this))
              rw [this] at hbm; exact absurd hbm (by decide)
          · simp [hbm, h1]
      exact hfold_lt 10 0 (by omega)
    have heq : polyMulNat a b = 0x211 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < 14
      · exact hbit_eq i hi
      · have h1 : (polyMulNat a b).testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt16384 (by have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 14 ≤ i by omega); norm_num at this; exact this))
        have h2 : (0x211 : ℕ).testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 0x211 < 16384) (by have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 14 ≤ i by omega); norm_num at this; exact this))
        rw [h1, h2]
    exact gf9Poly_irred_check ⟨a, ha32⟩ ha2 ⟨b, hb512⟩ hb2 heq
  by_cases hp4 : p.natDegree ≤ 4
  · exact hcheck p q hpq.symm hpdeg hp4 hqdeg (by omega)
  · exact hcheck q p (by rw [mul_comm, hpq]) hqdeg (by omega) hpdeg (by omega)

abbrev GF9 := AdjoinRoot gf9Poly

noncomputable instance : Fact (Irreducible gf9Poly) := ⟨gf9Poly_irreducible⟩

noncomputable def gf9Root : GF9 := AdjoinRoot.root gf9Poly

lemma gf9Root_pow9 : gf9Root ^ 9 = gf9Root ^ 4 + 1 := by
  have h0 : Polynomial.aeval gf9Root gf9Poly = 0 := by
    dsimp only [gf9Root]
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  dsimp only [gf9Poly] at h0
  simp only [map_add, map_pow, map_one, Polynomial.aeval_X] at h0
  have h1 := congrArg (fun z => z + (gf9Root ^ 4 + 1)) h0
  simp only [zero_add] at h1
  have h2 : gf9Root ^ 9 + gf9Root ^ 4 + 1 + (gf9Root ^ 4 + 1) = gf9Root ^ 9 := by
    have hchar : ∀ z : GF9, z + z = 0 := fun z => by
      rw [← two_smul F z, show (2 : F) = 0 by decide, zero_smul]
    calc gf9Root ^ 9 + gf9Root ^ 4 + 1 + (gf9Root ^ 4 + 1)
        = gf9Root ^ 9 + ((gf9Root ^ 4 + 1) + (gf9Root ^ 4 + 1)) := by ring
      _ = gf9Root ^ 9 + 0 := by rw [hchar]
      _ = gf9Root ^ 9 := add_zero _
  rw [h2] at h1
  exact h1

noncomputable def toGF9 (n : ℕ) : GF9 :=
  ∑ i : Fin 9, (if n.testBit i.val then (1 : F) else 0) • gf9Root ^ i.val

lemma toGF9_xor (a b : ℕ) : toGF9 (a ^^^ b) = toGF9 a + toGF9 b := by
  dsimp only [toGF9]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_xor, ← add_smul]
  cases a.testBit i.val <;> cases b.testBit i.val <;> simp [zmod2_add_self]

lemma toGF9_stepX (a : ℕ) (ha : a < 512) : toGF9 (gf9StepX a) = toGF9 a * gf9Root := by
  dsimp only [gf9StepX, toGF9]
  rw [Finset.sum_mul]
  have hsh_bit : ∀ i : Fin 9, (a <<< 1).testBit i.val =
      if i.val = 0 then false else a.testBit (i.val - 1) := by
    intro i
    rw [Nat.testBit_shiftLeft]
    by_cases hi : i.val = 0
    · simp [hi]
    · have : 1 ≤ i.val := by omega
      simp [hi, this]
  have hbit9 : (a <<< 1).testBit 9 = a.testBit 8 := by
    rw [Nat.testBit_shiftLeft]; simp
  have hsum_split : (∑ i : Fin 9, ((if a.testBit i.val then (1 : F) else 0) • gf9Root ^ i.val) * gf9Root) =
      (∑ i : Fin 8, (if a.testBit i.val then (1 : F) else 0) • gf9Root ^ (i.val + 1)) +
      (if a.testBit 8 then (1 : F) else 0) • gf9Root ^ 9 := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · apply Finset.sum_congr rfl; intro i _; simp [smul_mul_assoc, pow_succ]
    · simp [smul_mul_assoc, pow_succ]
  rw [hsum_split, gf9Root_pow9]
  have hsh_sum : (∑ i : Fin 9, (if (a <<< 1).testBit i.val then (1 : F) else 0) • gf9Root ^ i.val) =
      ∑ i : Fin 8, (if a.testBit i.val then (1 : F) else 0) • gf9Root ^ (i.val + 1) := by
    rw [Fin.sum_univ_succ]
    have h0 := hsh_bit 0
    simp only [Fin.val_zero, ↓reduceIte] at h0
    rw [Fin.val_zero, h0]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_smul, zero_add]
    apply Finset.sum_congr rfl
    intro x _
    have hx := hsh_bit x.succ
    simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hx
    rw [Fin.val_succ, hx]
  by_cases ha8 : a.testBit 8 = true
  · simp only [hbit9, ha8, ↓reduceIte, one_smul]
    change toGF9 ((a <<< 1) ^^^ 0x211) = _
    rw [toGF9_xor]
    dsimp only [toGF9] at hsh_sum ⊢
    rw [hsh_sum]
    have hbits : ∀ i : Fin 9, (0x211 : ℕ).testBit i.val = (i.val == 0 || i.val == 4) := by decide
    have h0x' : (∑ i : Fin 9, (if (0x211 : ℕ).testBit i.val then (1 : F) else 0) • gf9Root ^ i.val) =
        gf9Root ^ 4 + 1 := by
      simp_rw [hbits]
      simp [Fin.sum_univ_succ, add_comm]
    rw [h0x']
  · simp only [hbit9, ha8, Bool.false_eq_true, ↓reduceIte, zero_smul, add_zero]
    exact hsh_sum

lemma gf9StepX_lt (a : ℕ) (ha : a < 512) : gf9StepX a < 512 := by
  dsimp only [gf9StepX]
  have hs : a <<< 1 < 1024 := by rw [Nat.shiftLeft_eq]; omega
  split_ifs with h9
  · have h512 : 512 ≤ a <<< 1 := by
      have := Nat.ge_two_pow_of_testBit h9
      simpa using this
    have hsub : (a <<< 1) ^^^ 0x211 = ((a <<< 1) - 512) ^^^ 0x11 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor, Nat.testBit_xor]
      by_cases hi : i < 9
      · have h1 : ((a <<< 1) - 512).testBit i = (a <<< 1).testBit i := by
          have hdiv : a <<< 1 = ((a <<< 1) - 512) + 2 ^ 9 := by omega
          conv_rhs => rw [hdiv, testBit_add_two_pow (by omega : (a <<< 1) - 512 < 2 ^ 9)]
          simp [show i ≠ 9 by omega]
        have h2 : (0x211 : ℕ).testBit i = (0x11 : ℕ).testBit i := by interval_cases i <;> decide
        rw [h1, h2]
      · by_cases hi9 : i = 9
        · subst hi9
          have h1 : ((a <<< 1) - 512).testBit 9 = false := Nat.testBit_lt_two_pow (by omega)
          have h2 : (0x211 : ℕ).testBit 9 = true := by decide
          have h3 : (0x11 : ℕ).testBit 9 = false := by decide
          rw [h9, h1, h2, h3]; rfl
        · have h1 : (a <<< 1).testBit i = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hs (by have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 10 ≤ i by omega); norm_num at this; exact this))
          have h2 : ((a <<< 1) - 512).testBit i = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : (a <<< 1) - 512 < 512) (by have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 9 ≤ i by omega); norm_num at this; exact this))
          have h3 : (0x211 : ℕ).testBit i = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 0x211 < 1024) (by have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 10 ≤ i by omega); norm_num at this; exact this))
          have h4 : (0x11 : ℕ).testBit i = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 0x11 < 512) (by have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 9 ≤ i by omega); norm_num at this; exact this))
          rw [h1, h2, h3, h4]
    rw [hsub]
    exact Nat.xor_lt_two_pow (n := 9) (by omega) (by omega)
  · by_contra hge
    have hbit : (a <<< 1).testBit 9 = true := by
      have hdiv : a <<< 1 = ((a <<< 1) - 512) + 2 ^ 9 := by omega
      rw [hdiv, testBit_add_two_pow (by omega : (a <<< 1) - 512 < 2 ^ 9)]
      simp
    exact h9 hbit

lemma gf9MulAux_lt (n a b : ℕ) (ha : a < 512) : gf9MulAux n a b < 512 := by
  induction n generalizing a b with
  | zero => simp [gf9MulAux]
  | succ m ih =>
    dsimp only [gf9MulAux]
    have hrest := ih (gf9StepX a) (b >>> 1) (gf9StepX_lt a ha)
    split_ifs
    · exact Nat.xor_lt_two_pow (n := 9) hrest ha
    · exact hrest

lemma toGF9_mulAux (n a b : ℕ) (ha : a < 512) (hb : b < 2 ^ n) :
    toGF9 (gf9MulAux n a b) = toGF9 a * ∑ i : Fin n, (if b.testBit i.val then (1 : F) else 0) • gf9Root ^ i.val := by
  induction n generalizing a b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0
    simp [gf9MulAux, toGF9]
  | succ m ih =>
    dsimp only [gf9MulAux]
    have hb2 : b >>> 1 < 2 ^ m := by
      rw [Nat.shiftRight_eq_div_pow, pow_one, Nat.div_lt_iff_lt_mul (by norm_num)]
      simpa [pow_succ] using hb
    have hrest := ih (gf9StepX a) (b >>> 1) (gf9StepX_lt a ha) hb2
    rw [toGF9_stepX a ha] at hrest
    rw [Fin.sum_univ_succ, mul_add]
    have hshift : (∑ i : Fin m, (if (b >>> 1).testBit i.val then (1 : F) else 0) • gf9Root ^ i.val) * gf9Root =
        ∑ i : Fin m, (if b.testBit (i.val + 1) then (1 : F) else 0) • gf9Root ^ (i.val + 1) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.testBit_shiftRight, add_comm 1 i.val, smul_mul_assoc, pow_succ]
    have hrest' : toGF9 (gf9MulAux m (gf9StepX a) (b >>> 1)) =
        toGF9 a * ∑ i : Fin m, (if b.testBit (i.val + 1) then (1 : F) else 0) • gf9Root ^ (i.val + 1) := by
      rw [hrest, ← hshift]; ring
    have hbit0 : b.testBit 0 = decide (b % 2 = 1) := by
      simp [Nat.testBit_zero]
    by_cases hmod : b % 2 = 1
    · simp only [hmod, ↓reduceIte, hbit0, decide_true, Fin.val_zero, pow_zero, one_smul, mul_one,
        Fin.val_succ, toGF9_xor, hrest', add_comm]
    · simp only [hmod, ↓reduceIte, hbit0, decide_false, Bool.false_eq_true, Fin.val_zero, zero_smul,
        mul_zero, zero_add, Fin.val_succ, hrest']

lemma toGF9_mul (a b : Fin 512) : toGF9 (gf9Mul a b).val = toGF9 a.val * toGF9 b.val := by
  have hlt := gf9MulAux_lt 9 a.val b.val a.isLt
  have hmod : (gf9Mul a b).val = gf9MulAux 9 a.val b.val := Nat.mod_eq_of_lt hlt
  rw [hmod]
  exact toGF9_mulAux 9 a.val b.val a.isLt b.isLt

lemma finrank_GF9 : Module.finrank F GF9 = 9 := by
  let hpb := AdjoinRoot.powerBasis gf9Poly_monic.ne_zero
  rw [Module.finrank_eq_card_basis hpb.basis, Fintype.card_fin]
  dsimp only [hpb]
  rw [AdjoinRoot.powerBasis_dim]
  exact gf9Poly_natDegree

noncomputable def gf9Basis : Module.Basis (Fin 9) F GF9 :=
  (AdjoinRoot.powerBasis gf9Poly_monic.ne_zero).basis.reindex
    (finCongr gf9Poly_natDegree)

instance : Module.Finite F GF9 := Module.Finite.of_basis gf9Basis

lemma gf9Basis_apply (i : Fin 9) : gf9Basis i = gf9Root ^ i.val := by
  dsimp only [gf9Basis, gf9Root]
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  simp [AdjoinRoot.powerBasis_gen, finCongr]

noncomputable def toGF9Equiv : Fin 512 ≃ GF9 :=
  Equiv.ofBijective (fun n : Fin 512 => toGF9 n.val)
    ⟨by
      intro a b heq
      have hcoord : ∀ i : Fin 9, a.val.testBit i.val = b.val.testBit i.val := by
        intro i
        have h1 := congrArg (gf9Basis.coord i) heq
        dsimp only [toGF9] at h1
        have hval : ∀ n : ℕ, gf9Basis.coord i (∑ j : Fin 9, (if n.testBit j.val then (1 : F) else 0) • gf9Root ^ j.val) =
            if n.testBit i.val then 1 else 0 := by
          intro n
          rw [map_sum, Finset.sum_eq_single i]
          · rw [map_smul, ← gf9Basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
              Finsupp.single_eq_same, smul_eq_mul, mul_one]
          · intro j _ hne
            rw [map_smul, ← gf9Basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
              Finsupp.single_eq_of_ne hne.symm, smul_zero]
          · intro h'; exact absurd (Finset.mem_univ i) h'
        rw [hval a.val, hval b.val] at h1
        cases ha : a.val.testBit i.val <;> cases hb : b.val.testBit i.val <;> simp [ha, hb] at h1 ⊢
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < 9
      · exact hcoord ⟨i, hi⟩
      · have ha : a.val.testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt (by have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 9 ≤ i by omega); norm_num at this; exact this))
        have hb : b.val.testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (by have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 9 ≤ i by omega); norm_num at this; exact this))
        rw [ha, hb],
     by
      have : Finite GF9 := Module.finite_of_finite F
      let _ : Fintype GF9 := Fintype.ofFinite GF9
      have hcard : Fintype.card GF9 = 512 := by
        rw [Module.card_eq_pow_finrank (K := F) (V := GF9), finrank_GF9, ZMod.card]
        norm_num
      exact (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨by
          intro a b heq
          have hcoord : ∀ i : Fin 9, a.val.testBit i.val = b.val.testBit i.val := by
            intro i
            have h1 := congrArg (gf9Basis.coord i) heq
            dsimp only [toGF9] at h1
            have hval : ∀ n : ℕ, gf9Basis.coord i (∑ j : Fin 9, (if n.testBit j.val then (1 : F) else 0) • gf9Root ^ j.val) =
                if n.testBit i.val then 1 else 0 := by
              intro n
              rw [map_sum, Finset.sum_eq_single i]
              · rw [map_smul, ← gf9Basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
                  Finsupp.single_eq_same, smul_eq_mul, mul_one]
              · intro j _ hne
                rw [map_smul, ← gf9Basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
                  Finsupp.single_eq_of_ne hne.symm, smul_zero]
              · intro h'; exact absurd (Finset.mem_univ i) h'
            rw [hval a.val, hval b.val] at h1
            cases ha : a.val.testBit i.val <;> cases hb : b.val.testBit i.val <;> simp [ha, hb] at h1 ⊢
          apply Fin.ext
          apply Nat.eq_of_testBit_eq
          intro i
          by_cases hi : i < 9
          · exact hcoord ⟨i, hi⟩
          · have ha : a.val.testBit i = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt (by have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 9 ≤ i by omega); norm_num at this; exact this))
            have hb : b.val.testBit i = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (by have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 9 ≤ i by omega); norm_num at this; exact this))
            rw [ha, hb],
         by rw [Fintype.card_fin, hcard]⟩ |>.2⟩

noncomputable def mkGF9Func (mask : ℕ) : GF9 →ₗ[F] F :=
  ∑ i : Fin 9, if mask.testBit i.val then gf9Basis.coord i else 0

lemma mkGF9Func_toGF9 (mask : ℕ) (n : Fin 512) :
    mkGF9Func mask (toGF9 n.val) = if par9 (mask &&& n.val) then 1 else 0 := by
  dsimp only [mkGF9Func]
  rw [LinearMap.coe_sum, Finset.sum_apply]
  have hterm : ∀ i : Fin 9, (if mask.testBit i.val then gf9Basis.coord i else 0) (toGF9 n.val) =
      if (mask &&& n.val).testBit i.val then (1 : F) else 0 := by
    intro i
    rw [Nat.testBit_and]
    have hcoord : gf9Basis.coord i (toGF9 n.val) = if n.val.testBit i.val then 1 else 0 := by
      dsimp only [toGF9]
      rw [map_sum, Finset.sum_eq_single i]
      · rw [map_smul, ← gf9Basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro j _ hne
        rw [map_smul, ← gf9Basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne hne.symm, smul_zero]
      · intro h'; exact absurd (Finset.mem_univ i) h'
    cases hm : mask.testBit i.val <;> cases hn : n.val.testBit i.val <;> simp [hcoord, hm, hn]
  simp_rw [hterm]
  dsimp only [par9]
  have hfold : ∀ k : ℕ, (∑ i ∈ Finset.range k, if (mask &&& n.val).testBit i then (1 : F) else 0) =
      if (List.range k).foldl (fun acc i => xor acc ((mask &&& n.val).testBit i)) false then 1 else 0 := by
    intro k
    induction k with
    | zero => simp
    | succ s ihs =>
      rw [Finset.sum_range_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ihs]
      cases (List.range s).foldl (fun acc i => xor acc ((mask &&& n.val).testBit i)) false <;>
        cases (mask &&& n.val).testBit s <;> decide
  rw [Fin.sum_univ_eq_sum_range (fun i => if (mask &&& n.val).testBit i then (1 : F) else 0) 9]
  exact hfold 9

lemma exists_gf9_pencil :
    ∃ (u0 : Idx → GF9) (f0 : Idx → (GF9 →ₗ[F] F)) (β : GF9),
      β ≠ 0 ∧ ∀ y : GF9, y ≠ 0 → y ≠ β → hits2 (fun i j => f0 i (y * u0 j)) := by
  let idxTo4 : Idx → Fin 4 := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
  let u0 : Idx → GF9 := fun j => toGF9 (uWit (idxTo4 j)).val
  let f0 : Idx → (GF9 →ₗ[F] F) := fun i => mkGF9Func (fWit (idxTo4 i))
  let β : GF9 := toGF9 285
  have h0_eq : toGF9 0 = 0 := by simp [toGF9]
  have hβ0 : β ≠ 0 := by
    intro h
    have heq : toGF9Equiv ⟨285, by omega⟩ = toGF9Equiv ⟨0, by omega⟩ := h.trans h0_eq.symm
    have hval := congrArg Fin.val (toGF9Equiv.injective heq)
    norm_num at hval
  refine ⟨u0, f0, β, hβ0, ?_⟩
  intro y hy0 hyβ
  let yn : Fin 512 := toGF9Equiv.symm y
  have hyeq : y = toGF9 yn.val := (toGF9Equiv.apply_symm_apply y).symm
  have hyn0 : yn.val ≠ 0 := by
    intro h0
    apply hy0
    rw [hyeq, h0, h0_eq]
  have hyn285 : yn.val ≠ 285 := by
    intro h285
    apply hyβ
    rw [hyeq, h285]
  have hbool := witHitsBool_all yn hyn0 hyn285
  have hentry : ∀ i j : Idx, f0 i (y * u0 j) = if witEntry yn (idxTo4 i) (idxTo4 j) then 1 else 0 := by
    intro i j
    dsimp only [f0, u0, witEntry]
    rw [hyeq, ← toGF9_mul, mkGF9Func_toGF9]
    rfl
  let M : Matrix Idx Idx F := fun i j => f0 i (y * u0 j)
  refine (hits2_iff_det M).mpr ?_
  have h00 : idxTo4 (0, 0) = 0 := rfl
  have h01 : idxTo4 (0, 1) = 1 := rfl
  have h10 : idxTo4 (1, 0) = 2 := rfl
  have h11 : idxTo4 (1, 1) = 3 := rfl
  have h2_0 : detI2 (blk0 M) =
      if detI2Bool (witEntry yn 0 0) (witEntry yn 0 1) (witEntry yn 1 0) (witEntry yn 1 1) then 1 else 0 := by
    dsimp only [detI2, detI2Bool]
    rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply]
    dsimp only [blk0, M]
    simp only [hentry, h00, h01]
    cases witEntry yn 0 0 <;> cases witEntry yn 0 1 <;> cases witEntry yn 1 0 <;> cases witEntry yn 1 1 <;> decide
  have h2_1 : detI2 (blk1 M) =
      if detI2Bool (witEntry yn 2 2) (witEntry yn 2 3) (witEntry yn 3 2) (witEntry yn 3 3) then 1 else 0 := by
    dsimp only [detI2, detI2Bool]
    rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply]
    dsimp only [blk1, M]
    simp only [hentry, h10, h11]
    cases witEntry yn 2 2 <;> cases witEntry yn 2 3 <;> cases witEntry yn 3 2 <;> cases witEntry yn 3 3 <;> decide
  have h4 : detI4 M = if detI4Bool (witEntry yn) then 1 else 0 := by
    dsimp only [detI4]
    let e4 : Fin 4 ≃ Idx :=
      { toFun := ![((0 : Fin 2), (0 : Fin 2)), (0, 1), (1, 0), (1, 1)]
        invFun := idxTo4
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> rfl }
    have hsub : Matrix.det (1 + M) =
        Matrix.det (Matrix.submatrix (1 + M) e4 e4) :=
      (Matrix.det_submatrix_equiv_self e4 (1 + M)).symm
    rw [hsub]
    let gB : Fin 4 → Fin 4 → Bool := fun i j => if i = j then !(witEntry yn i j) else witEntry yn i j
    have hg_eq : ∀ i j : Fin 4,
        (Matrix.submatrix (1 + M) e4 e4) i j =
        if gB i j then (1 : F) else 0 := by
      intro i j
      rw [Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply]
      dsimp only [M, gB]
      have hidx : ∀ a : Fin 4, idxTo4 (e4 a) = a := fun a => e4.left_inv a
      rw [hentry, hidx i, hidx j]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; cases witEntry yn i i <;> decide
      · have heij : e4 i ≠ e4 j := fun h => hij (e4.injective h)
        simp only [hij, heij, ↓reduceIte, zero_add]
    have hdet4_laplace : ∀ (g : Fin 4 → Fin 4 → Bool),
        Matrix.det (Matrix.of (fun i j : Fin 4 => if g i j then (1 : F) else 0)) =
        if (xor (xor (xor (m2Bool g 0 1 0 1 && m2Bool g 2 3 2 3)
                          (m2Bool g 0 1 0 2 && m2Bool g 2 3 1 3))
                     (xor (m2Bool g 0 1 0 3 && m2Bool g 2 3 1 2)
                          (m2Bool g 0 1 1 2 && m2Bool g 2 3 0 3)))
                (xor (m2Bool g 0 1 1 3 && m2Bool g 2 3 0 2)
                     (m2Bool g 0 1 2 3 && m2Bool g 2 3 0 1))) then (1 : F) else 0 := by
      intro g
      let b2z : Bool → F := fun b => if b then 1 else 0
      have hb_and : ∀ a b : Bool, b2z (a && b) = b2z a * b2z b := by decide
      have hb_xor : ∀ a b : Bool, b2z (xor a b) = b2z a + b2z b := by decide
      change Matrix.det (Matrix.of (fun i j : Fin 4 => b2z (g i j))) = b2z _
      simp only [m2Bool, hb_xor, hb_and]
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
        show (0 : Fin 4).succAbove 0 = 1 from rfl, show (0 : Fin 4).succAbove 1 = 2 from rfl,
        show (0 : Fin 4).succAbove 2 = 3 from rfl,
        show (1 : Fin 4).succAbove 0 = 0 from rfl, show (1 : Fin 4).succAbove 1 = 2 from rfl,
        show (1 : Fin 4).succAbove 2 = 3 from rfl,
        show (2 : Fin 4).succAbove 0 = 0 from rfl, show (2 : Fin 4).succAbove 1 = 1 from rfl,
        show (2 : Fin 4).succAbove 2 = 3 from rfl,
        show (3 : Fin 4).succAbove 0 = 0 from rfl, show (3 : Fin 4).succAbove 1 = 1 from rfl,
        show (3 : Fin 4).succAbove 2 = 2 from rfl,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl,
        Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
        sub_eq_add_neg, zmod2_neg]
      ring
    have hmat_eq : Matrix.submatrix (1 + M) e4 e4 =
        Matrix.of (fun i j : Fin 4 => if gB i j then (1 : F) else 0) := by
      ext i j; exact hg_eq i j
    rw [hmat_eq, hdet4_laplace gB]
    rfl
  rw [h2_0, h2_1, h4]
  dsimp only [witHitsBool] at hbool
  cases hA : detI2Bool (witEntry yn 0 0) (witEntry yn 0 1) (witEntry yn 1 0) (witEntry yn 1 1) <;>
  cases hB : detI2Bool (witEntry yn 2 2) (witEntry yn 2 3) (witEntry yn 3 2) (witEntry yn 3 3) <;>
  cases hC : detI4Bool (witEntry yn) <;>
    simp [hA, hB, hC] at hbool ⊢

end GF9Witness

section SubfieldEmbed

lemma poly_add_pow_two_pow (a b : Polynomial F) (n : ℕ) :
    (a + b) ^ (2 ^ n) = a ^ (2 ^ n) + b ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, ih]
    have h2 : ∀ u v : Polynomial F, (u + v) ^ 2 = u ^ 2 + v ^ 2 := by
      intro u v
      have hchar : ∀ w : Polynomial F, w + w = 0 := fun w => by
        rw [← two_smul F w, show (2 : F) = 0 by decide, zero_smul]
      calc (u + v) ^ 2 = u ^ 2 + (u * v + u * v) + v ^ 2 := by ring
        _ = u ^ 2 + 0 + v ^ 2 := by rw [hchar]
        _ = u ^ 2 + v ^ 2 := by ring
    rw [h2, ← pow_mul, ← pow_mul]

lemma X_pow_sub_X_dvd_tower (m : ℕ) (hm : 1 ≤ m) :
    (Polynomial.X ^ 512 - Polynomial.X : Polynomial F) ∣ Polynomial.X ^ (2 ^ (9 * m)) - Polynomial.X := by
  induction m with
  | zero => omega
  | succ s ih =>
    cases s with
    | zero =>
      simp
    | succ r =>
      have hih := ih (by omega)
      have hsplit : (Polynomial.X ^ (2 ^ (9 * (r + 1 + 1))) - Polynomial.X : Polynomial F) =
          (Polynomial.X ^ (2 ^ (9 * (r + 1))) - Polynomial.X) ^ 512 +
          (Polynomial.X ^ 512 - Polynomial.X) := by
        have hneg : ∀ w : Polynomial F, -w = w := fun w => by
          have h0 : w + w = 0 := by rw [← two_smul F w, show (2 : F) = 0 by decide, zero_smul]
          exact eq_neg_of_add_eq_zero_left h0 |>.symm
        have hchar : (Polynomial.X ^ (2 ^ (9 * (r + 1))) - Polynomial.X : Polynomial F) ^ 512 =
            (Polynomial.X ^ (2 ^ (9 * (r + 1)))) ^ 512 - Polynomial.X ^ 512 := by
          rw [sub_eq_add_neg, sub_eq_add_neg, hneg, hneg, show (512 : ℕ) = 2 ^ 9 by norm_num]
          exact poly_add_pow_two_pow _ _ 9
        rw [hchar, ← pow_mul]
        have hexp : 2 ^ (9 * (r + 1)) * 512 = 2 ^ (9 * (r + 1 + 1)) := by
          rw [show (512 : ℕ) = 2 ^ 9 by norm_num, ← pow_add]; congr 1
        rw [hexp]
        ring
      rw [hsplit]
      exact dvd_add (dvd_pow hih (by norm_num)) (dvd_refl _)

lemma gf9Poly_dvd_X512_sub_X : gf9Poly ∣ (Polynomial.X ^ 512 - Polynomial.X : Polynomial F) := by
  have : Finite GF9 := Module.finite_of_finite F
  let _ : Fintype GF9 := Fintype.ofFinite GF9
  have hcard : Fintype.card GF9 = 512 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := GF9), finrank_GF9, ZMod.card]
    norm_num
  have hpow : gf9Root ^ 512 = gf9Root := by
    rw [← hcard]
    exact FiniteField.pow_card gf9Root
  have haeval : Polynomial.aeval gf9Root (Polynomial.X ^ 512 - Polynomial.X : Polynomial F) = 0 := by
    simp [hpow]
  have ha0 : Polynomial.aeval gf9Root gf9Poly = 0 := by
    dsimp only [gf9Root]
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hmin : minpoly F gf9Root = gf9Poly :=
    (minpoly.eq_of_irreducible_of_monic gf9Poly_irreducible ha0 gf9Poly_monic).symm
  rw [← hmin]
  exact minpoly.dvd F gf9Root haeval

lemma exists_gf9_algHom {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    (k : ℕ) (hk : Module.finrank F K = k) (h9 : 9 ∣ k) (hk0 : 0 < k) :
    Nonempty (GF9 →ₐ[F] K) := by
  rcases h9 with ⟨m, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hdvd : gf9Poly ∣ (Polynomial.X ^ (2 ^ (9 * m)) - Polynomial.X : Polynomial F) :=
    dvd_trans gf9Poly_dvd_X512_sub_X (X_pow_sub_X_dvd_tower m hm1)
  have : Finite K := Module.finite_of_finite F
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 2 ^ (9 * m) := by
    rw [Module.card_eq_pow_finrank (K := F) (V := K), hk, ZMod.card]
  have hmap_dvd : gf9Poly.map (algebraMap F K) ∣ (Polynomial.X ^ Fintype.card K - Polynomial.X : Polynomial K) := by
    rw [hcardK]
    simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] using
      Polynomial.map_dvd (algebraMap F K) hdvd
  let Pbig : Polynomial K := Polynomial.X ^ Fintype.card K - Polynomial.X
  have hPbig_ne : Pbig ≠ 0 := by
    intro h0
    have hcard2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
    have hc : Pbig.coeff (Fintype.card K) = 1 := by
      simp [Pbig, Polynomial.coeff_X_pow, Polynomial.coeff_X, show 1 ≠ Fintype.card K by omega]
    rw [h0] at hc; simp at hc
  have hPbig_deg : Pbig.natDegree = Fintype.card K := by
    have hcard2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
    dsimp only [Pbig]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow _
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
  have hsplits_big : Polynomial.Splits Pbig := by
    rw [Polynomial.splits_iff_card_roots]
    have hle : Pbig.roots.card ≤ Pbig.natDegree := Polynomial.card_roots' Pbig
    have hge : Fintype.card K ≤ Pbig.roots.card := by
      have hsub : (Finset.univ : Finset K).val ≤ Pbig.roots := by
        rw [Multiset.le_iff_subset (Finset.univ : Finset K).nodup]
        intro a _
        rw [Polynomial.mem_roots hPbig_ne, Polynomial.IsRoot.def]
        dsimp only [Pbig]
        simp [FiniteField.pow_card a]
      simpa using Multiset.card_le_card hsub
    omega
  have hsplits : Polynomial.Splits (gf9Poly.map (algebraMap F K)) :=
    Polynomial.Splits.of_dvd hsplits_big hPbig_ne hmap_dvd
  have hdeg : (gf9Poly.map (algebraMap F K)).natDegree = 9 := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap F K))]
    exact gf9Poly_natDegree
  have hcards : (gf9Poly.map (algebraMap F K)).roots.card = 9 := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits, hdeg]
  have hne_roots : (gf9Poly.map (algebraMap F K)).roots ≠ 0 := by
    intro h0; rw [h0, Multiset.card_zero] at hcards; omega
  obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne_roots
  have hr' : Polynomial.IsRoot (gf9Poly.map (algebraMap F K)) r :=
    (Polynomial.mem_roots (by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega)).mp hr
  have haeval : Polynomial.aeval r gf9Poly = 0 := by
    rwa [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.IsRoot.def]
  let f : GF9 →+* K := AdjoinRoot.lift (algebraMap F K) r (by
    simpa [Polynomial.aeval_def] using haeval)
  exact ⟨{ toRingHom := f, commutes' := fun c => AdjoinRoot.lift_of _ }⟩

end SubfieldEmbed

section MainProof

lemma exists_unserved_511 {K : Type} [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K]
    (k : ℕ) (basis : Module.Basis (Fin k) F K) (h9k : 9 ≤ k) :
    ∃ Z : Finset K, (0 : K) ∉ Z ∧ Z.card = 511 ∧
      ¬ ∃ (u : Idx → K) (f : Idx → (K →ₗ[F] F)),
          ∀ z ∈ Z, hits2 (fun i j => f i (z⁻¹ * u j)) := by
  let emb : (Fin 9 → F) →ₗ[F] K :=
    { toFun := fun x => ∑ i : Fin 9, x i • basis ⟨i.val, by omega⟩
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [mul_smul, Finset.smul_sum] }
  have hemb_inj : Function.Injective emb := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    ext j
    have hrep := congrArg (basis.coord ⟨j.val, by omega⟩) hx
    change basis.coord ⟨j.val, by omega⟩ (∑ i : Fin 9, x i • basis ⟨i.val, by omega⟩) =
      basis.coord ⟨j.val, by omega⟩ 0 at hrep
    rw [map_sum, map_zero, Finset.sum_eq_single j] at hrep
    · rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one] at hrep
      exact hrep
    · intro i _ hne
      have hne' : (⟨j.val, by omega⟩ : Fin k) ≠ ⟨i.val, by omega⟩ := fun h =>
        hne (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h).symm)
      rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hne', smul_zero]
    · intro h'; exact absurd (Finset.mem_univ j) h'
  let Wnz : Finset (Fin 9 → F) := Finset.univ.erase 0
  let Z : Finset K := Wnz.image (fun x => (emb x)⁻¹)
  have hZ0 : (0 : K) ∉ Z := by
    intro h0
    rcases Finset.mem_image.mp h0 with ⟨x, hx, heq⟩
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have he0 : emb x ≠ 0 := fun h => hx0 (hemb_inj (h.trans (map_zero emb).symm))
    exact inv_ne_zero he0 heq
  have hZcard : Z.card = 511 := by
    dsimp only [Z, Wnz]
    rw [Finset.card_image_of_injective _ (fun a b h => hemb_inj (inv_injective h)),
      Finset.card_erase_of_mem (Finset.mem_univ 0)]
    simp [Fintype.card_pi, ZMod.card]
  refine ⟨Z, hZ0, hZcard, ?_⟩
  rintro ⟨u, f, hhits⟩
  let Hlin : (Fin 9 → F) →ₗ[F] Matrix Idx Idx F :=
    { toFun := fun x i j => f i (emb x * u j)
      map_add' := fun x y => by
        ext i j
        change f i (emb (x + y) * u j) = f i (emb x * u j) + f i (emb y * u j)
        rw [map_add, add_mul, map_add]
      map_smul' := fun c x => by
        ext i j
        change f i (emb (c • x) * u j) = c * f i (emb x * u j)
        rw [map_smul, smul_mul_assoc, map_smul, smul_eq_mul] }
  obtain ⟨x, hx0, hnot⟩ := exists_blind_in_nine_space Hlin
  have hz : (emb x)⁻¹ ∈ Z := Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩, rfl⟩
  have hhit := hhits (emb x)⁻¹ hz
  change ¬ hits2 (fun i j => f i (emb x * u j)) at hnot
  apply hnot
  simpa [inv_inv] using hhit

lemma all_lt_511_served {K : Type} [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K]
    (k : ℕ) (hk : Module.finrank F K = k) (h9 : 9 ∣ k) (hk0 : 0 < k)
    (Z : Finset K) (hZ0 : (0 : K) ∉ Z) (hZlt : Z.card < 511) :
    ∃ (u : Idx → K) (f : Idx → (K →ₗ[F] F)),
      ∀ z ∈ Z, hits2 (fun i j => f i (z⁻¹ * u j)) := by
  obtain ⟨φ⟩ := exists_gf9_algHom k hk h9 hk0
  letI : Algebra GF9 K := φ.toRingHom.toAlgebra
  have hsmul_def : ∀ (a : GF9) (x : K), a • x = φ a * x := fun _ _ => rfl
  let L1 : Submodule GF9 K := Submodule.span GF9 {(1 : K)}
  obtain ⟨M, hM⟩ := Submodule.exists_isCompl L1
  let eLM : (L1 × M) ≃ₗ[GF9] K := Submodule.prodEquivOfIsCompl L1 M hM
  let e1 : GF9 ≃ₗ[GF9] L1 :=
    { toFun := fun a => ⟨φ a, by
        have : φ a = a • (1 : K) := by rw [hsmul_def, mul_one]
        rw [this]
        exact Submodule.smul_mem L1 a (Submodule.subset_span rfl)⟩
      invFun := fun y => Classical.choose (Submodule.mem_span_singleton.mp y.2)
      left_inv := fun a => by
        have hspec := Classical.choose_spec (Submodule.mem_span_singleton.mp
          (show φ a ∈ L1 from by
            have : φ a = a • (1 : K) := by rw [hsmul_def, mul_one]
            rw [this]; exact Submodule.smul_mem L1 a (Submodule.subset_span rfl)))
        rw [hsmul_def, mul_one] at hspec
        exact φ.injective hspec
      right_inv := fun y => by
        apply Subtype.ext
        have hspec := Classical.choose_spec (Submodule.mem_span_singleton.mp y.2)
        rw [hsmul_def, mul_one] at hspec
        exact hspec
      map_add' := fun a b => by apply Subtype.ext; simp [map_add]
      map_smul' := fun c a => by apply Subtype.ext; simp [hsmul_def, map_mul] }
  let p : K →ₗ[GF9] GF9 := e1.symm.toLinearMap.comp ((LinearMap.fst GF9 L1 M).comp eLM.symm.toLinearMap)
  have hp1 : p 1 = 1 := by
    have he : eLM (e1 1, 0) = (1 : K) := by
      change (e1 1 : K) + 0 = 1
      simp [e1]
    dsimp only [p]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, ← he, LinearEquiv.symm_apply_apply, LinearMap.fst_apply,
      LinearEquiv.symm_apply_apply]
  have hp_surj : Function.Surjective p := fun a => ⟨φ a, by
    have : φ a = a • (1 : K) := by rw [hsmul_def, mul_one]
    rw [this, map_smul, hp1, smul_eq_mul, mul_one]⟩
  have : Finite K := Module.finite_of_finite F
  let _ : Fintype K := Fintype.ofFinite K
  have : Finite GF9 := Module.finite_of_finite F
  let _ : Fintype GF9 := Fintype.ofFinite GF9
  have hcardGF9 : Fintype.card GF9 = 512 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := GF9), finrank_GF9, ZMod.card]
    norm_num
  have hker_card : ∀ w : K, w ≠ 0 →
      512 * (Finset.univ.filter (fun c : K => p (c * w) = 0)).card = Fintype.card K := by
    intro w hw
    let ψ : K →ₗ[GF9] GF9 :=
      { toFun := fun c => p (c * w)
        map_add' := fun c1 c2 => by simp [add_mul, map_add]
        map_smul' := fun a c => by
          have : (a • c) * w = a • (c * w) := by simp [hsmul_def, mul_assoc]
          rw [this, map_smul]; rfl }
    have hψ_surj : Function.Surjective ψ := by
      intro y
      obtain ⟨x, hx⟩ := hp_surj y
      refine ⟨x * w⁻¹, ?_⟩
      change p (x * w⁻¹ * w) = y
      rw [mul_assoc, inv_mul_cancel₀ hw, mul_one, hx]
    let Ker := Finset.univ.filter (fun c : K => ψ c = 0)
    have hfib : ∀ y : GF9, (Finset.univ.filter (fun c : K => ψ c = y)).card = Ker.card := by
      intro y
      obtain ⟨c0, hc0⟩ := hψ_surj y
      have himg : Finset.univ.filter (fun c : K => ψ c = y) = Ker.image (fun z => c0 + z) := by
        ext c
        simp only [Ker, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hc
          refine ⟨c - c0, ?_, by abel⟩
          rw [map_sub, hc, hc0, sub_self]
        · rintro ⟨z, hz, rfl⟩
          rw [map_add, hz, add_zero, hc0]
      rw [himg, Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)]
    have hpart : (Finset.univ : Finset K) =
        (Finset.univ : Finset GF9).biUnion (fun y => Finset.univ.filter (fun c : K => ψ c = y)) := by
      ext c; simp
    have hpw : ((Finset.univ : Finset GF9) : Set GF9).PairwiseDisjoint
        (fun y => Finset.univ.filter (fun c : K => ψ c = y)) := by
      intro y1 _ y2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have htot : (Finset.univ : Finset K).card = 512 * Ker.card := by
      conv_lhs => rw [hpart]
      rw [Finset.card_biUnion hpw, Finset.sum_congr rfl (fun y _ => hfib y), Finset.sum_const,
        Finset.card_univ, hcardGF9, smul_eq_mul]
    simpa [Ker, ψ, Finset.card_univ] using htot.symm
  let Bad : Finset K := Z.biUnion (fun z => Finset.univ.filter (fun c : K => p (c * z⁻¹) = 0))
  have hBad_lt : Bad.card < Fintype.card K := by
    have h1 : 512 * Bad.card ≤ Z.card * Fintype.card K := by
      calc 512 * Bad.card
          ≤ 512 * ∑ z ∈ Z, (Finset.univ.filter (fun c : K => p (c * z⁻¹) = 0)).card :=
            Nat.mul_le_mul_left 512 Finset.card_biUnion_le
        _ = ∑ z ∈ Z, 512 * (Finset.univ.filter (fun c : K => p (c * z⁻¹) = 0)).card := Finset.mul_sum _ _ _
        _ = ∑ _z ∈ Z, Fintype.card K := by
            apply Finset.sum_congr rfl
            intro z hz
            have hz0 : z ≠ 0 := fun h => hZ0 (h ▸ hz)
            exact hker_card z⁻¹ (inv_ne_zero hz0)
        _ = Z.card * Fintype.card K := by rw [Finset.sum_const, smul_eq_mul]
    have hposK : 0 < Fintype.card K := Fintype.card_pos
    have h2 : Z.card * Fintype.card K < 512 * Fintype.card K :=
      Nat.mul_lt_mul_of_pos_right (by omega) hposK
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2)
  have hc_ex : ∃ c : K, c ∉ Bad := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset K) ⊆ Bad := fun c _ => hall c
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  rcases hc_ex with ⟨c, hc⟩
  have hc_nz : ∀ z ∈ Z, p (c * z⁻¹) ≠ 0 := by
    intro z hz h0
    exact hc (Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨Finset.mem_univ c, h0⟩⟩)
  let Img : Finset GF9 := Z.image (fun z => p (c * z⁻¹))
  have hImg_lt : Img.card < ((Finset.univ : Finset GF9).erase 0).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcardGF9]
    exact lt_of_le_of_lt Finset.card_image_le hZlt
  have hb_ex : ∃ b ∈ (Finset.univ : Finset GF9).erase 0, b ∉ Img := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset GF9).erase 0 ⊆ Img := hall
    have hle := Finset.card_le_card hsub
    omega
  rcases hb_ex with ⟨b, hb_mem, hb_not⟩
  have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb_mem).1
  obtain ⟨u0, f0, β, hβ0, hgf9⟩ := exists_gf9_pencil
  let scale : GF9 := β * b⁻¹
  let c' : K := φ scale * c
  let pF : K →ₗ[F] GF9 :=
    { toFun := p
      map_add' := p.map_add'
      map_smul' := fun a x => by
        have h1 : a • x = (algebraMap F GF9 a) • x := by
          rw [hsmul_def, AlgHom.commutes, Algebra.smul_def]
        rw [h1, map_smul]
        change (algebraMap F GF9 a) * p x = a • p x
        rw [Algebra.smul_def] }
  refine ⟨fun j => c' * φ (u0 j), fun i => (f0 i).comp pF, ?_⟩
  intro z hz
  have harg : ∀ i j : Idx,
      ((f0 i).comp pF) (z⁻¹ * (c' * φ (u0 j))) = f0 i ((scale * p (c * z⁻¹)) * u0 j) := by
    intro i j
    dsimp only [pF, c']
    rw [LinearMap.comp_apply]
    have hrearr : z⁻¹ * (φ scale * c * φ (u0 j)) = (scale * u0 j) • (c * z⁻¹) := by
      rw [hsmul_def, map_mul φ scale (u0 j)]; ring
    rw [hrearr]
    change f0 i (p ((scale * u0 j) • (c * z⁻¹))) = f0 i (scale * p (c * z⁻¹) * u0 j)
    rw [map_smul]
    congr 1
    simp [smul_eq_mul]; ring
  simp_rw [harg]
  have hy0 : scale * p (c * z⁻¹) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hβ0 (inv_ne_zero hb0)) (hc_nz z hz)
  have hyβ : scale * p (c * z⁻¹) ≠ β := by
    intro heq
    have hpb : p (c * z⁻¹) = b := by
      have h1 : (β * b⁻¹) * p (c * z⁻¹) = β * (b⁻¹ * b) := by
        rw [inv_mul_cancel₀ hb0, mul_one]; exact heq
      rw [mul_assoc] at h1
      exact mul_left_cancel₀ (inv_ne_zero hb0) (mul_left_cancel₀ hβ0 h1)
    exact hb_not (Finset.mem_image.mpr ⟨z, hz, hpb⟩)
  exact hgf9 (scale * p (c * z⁻¹)) hy0 hyβ

end MainProof

end PEqualNP.Outside.L_meta_57313_aux

theorem PEqualNP.Outside.L_meta_57313 : (
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [Algebra F K] [FiniteDimensional F K]
    (k : ℕ) (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
  let n := k+1
  let point : Fin n → K := Fin.cases 0 basis
  let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
  let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
      (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
  let serves := fun (s : ℕ) (Z : Finset K) =>
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T s ∧ ∀ z ∈ Z, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)

  k % 2 = 1 → 9 ∣ k →
    IsLeast {m : ℕ | ∃ Z : Finset K, (0 : K) ∉ Z ∧ Z.card = m ∧ ¬ serves 2 Z} 511) := by
  open PEqualNP.Outside.L_meta_57313_aux in
  intro nonlinear depths fits F K _ _ _ k basis bit hbit n point mult residual serves hodd h9
  classical
  have hfinK : Module.finrank F K = k := by
    rw [Module.finrank_eq_card_basis basis, Fintype.card_fin]
  have hkpos : 0 < k := by omega
  have h9k : 9 ≤ k := Nat.le_of_dvd hkpos h9
  have hcrit : ∀ (Z : Finset K), (0 : K) ∉ Z →
      (serves 2 Z ↔ ∃ (u : Idx → K) (f : Idx → (K →ₗ[F] F)),
        ∀ z ∈ Z, hits2 (fun i j => f i (z⁻¹ * u j))) :=
    fun Z hZ0 => PEqualNP.Outside.L_meta_29768 K k basis bit hbit hodd 2 Z hZ0
  constructor
  · obtain ⟨Z, hZ0, hZcard, hnot⟩ := exists_unserved_511 k basis h9k
    exact ⟨Z, hZ0, hZcard, fun hs => hnot ((hcrit Z hZ0).mp hs)⟩
  · intro m hm
    rcases hm with ⟨Z, hZ0, rfl, hnot⟩
    by_contra hlt
    have hZlt : Z.card < 511 := by omega
    exact hnot ((hcrit Z hZ0).mpr (all_lt_511_served k hfinK h9 hkpos Z hZ0 hZlt))
