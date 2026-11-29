import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_59528

abbrev F := ZMod 2

private lemma zmod2_cases (a : F) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod2_add_self (a : F) : a + a = 0 := by
  revert a; decide

private lemma zmod2_mul_self (a : F) : a * a = a := by
  revert a; decide

private lemma zmod2_sub_eq_add (a b : F) : a - b = a + b := by
  revert a b; decide

private lemma zmod2_eq_one_of_ne_zero {a : F} (h : a ≠ 0) : a = 1 := by
  rcases zmod2_cases a with rfl | rfl
  · exact (h rfl).elim
  · rfl

private lemma zmod2_quad_id (A B G : F) :
    A + (B + G) + A * (B + G) + G * (G + A) = A + B + A * B := by
  revert A B G; decide

private lemma zmod2_or_ne_zero (A B : F) :
    (A + B + A * B ≠ 0) ↔ (A ≠ 0 ∨ B ≠ 0) := by
  revert A B; decide

private lemma char2_two_eq_zero {K : Type} [Field K] [Algebra F K] : (2 : K) = 0 := by
  calc (2 : K) = algebraMap F K 2 := (map_ofNat (algebraMap F K) 2).symm
    _ = algebraMap F K 0 := by rw [show (2 : F) = 0 by decide]
    _ = 0 := map_zero _

private lemma char2_add_self {K : Type} [Field K] [Algebra F K] (x : K) : x + x = 0 := by
  calc x + x = (2 : K) * x := by ring
    _ = 0 := by rw [char2_two_eq_zero, zero_mul]

private lemma char2_sq_inj {K : Type} [Field K] [Algebra F K] :
    Function.Injective (fun y : K => y * y) := by
  intro x y hxy
  dsimp only at hxy
  have h2 : (2 : K) = 0 := char2_two_eq_zero
  have hsub : (x - y) * (x - y) = 0 := by
    have h1 : (x - y) * (x - y) = (x * x - y * y) - (2 : K) * (x * y) + (2 : K) * (y * y) := by ring
    rw [h1, hxy, sub_self, h2]
    ring
  rcases mul_eq_zero.mp hsub with h | h <;> exact sub_eq_zero.mp h

private def Q4 {K : Type} [Field K] [Algebra F K] (a b c d : K →ₗ[F] F) (x : K) : F :=
  a x + d x + a x * d x + b x * c x

private lemma minorSum_one_iff (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) F) :
    (let sub := fun (J : Finset (Fin 1 × Fin 2)) =>
      Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val)
     ∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
        (fun J => J.image Prod.fst = U)), Matrix.det (sub J)) ≠ 0) ↔
    (H (0, 0) (0, 0) + H (0, 1) (0, 1) +
     H (0, 0) (0, 0) * H (0, 1) (0, 1) + H (0, 0) (0, 1) * H (0, 1) (0, 0) ≠ 0) := by
  dsimp only
  have hU_eq : ∀ U : Finset (Fin 1), U.Nonempty ↔ U = {0} := by
    intro U
    constructor
    · rintro ⟨x, hx⟩
      ext y
      fin_cases x
      fin_cases y
      have hx0 : (0 : Fin 1) ∈ U := hx
      simp [hx0]
    · rintro rfl
      exact ⟨0, by simp⟩
  have hfilt : ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
      (fun J => J.image Prod.fst = {0})) =
      ({({(0, 0)} : Finset (Fin 1 × Fin 2)), {(0, 1)}, {(0, 0), (0, 1)}} :
        Finset (Finset (Fin 1 × Fin 2))) := by
    decide
  have hdet_single : ∀ p : Fin 1 × Fin 2,
      Matrix.det (Matrix.submatrix H (fun i : ↥({p} : Finset (Fin 1 × Fin 2)) => i.val)
        (fun j : ↥({p} : Finset (Fin 1 × Fin 2)) => j.val)) = H p p := by
    intro p
    let e : Fin 1 ≃ ↥({p} : Finset (Fin 1 × Fin 2)) :=
      { toFun := fun _ => ⟨p, Finset.mem_singleton_self p⟩
        invFun := fun _ => 0
        left_inv := fun i => by fin_cases i; rfl
        right_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext
          exact (Finset.mem_singleton.mp hx).symm }
    rw [← Matrix.det_reindex_self e.symm]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, e]
  have hdet_pair :
      Matrix.det (Matrix.submatrix H (fun i : ↥({(0, 0), (0, 1)} : Finset (Fin 1 × Fin 2)) => i.val)
        (fun j : ↥({(0, 0), (0, 1)} : Finset (Fin 1 × Fin 2)) => j.val)) =
      H (0, 0) (0, 0) * H (0, 1) (0, 1) + H (0, 0) (0, 1) * H (0, 1) (0, 0) := by
    let S2 : Finset (Fin 1 × Fin 2) := {(0, 0), (0, 1)}
    let e : Fin 2 ≃ ↥S2 :=
      { toFun := fun i => if i = 0 then ⟨(0, 0), by simp [S2]⟩ else ⟨(0, 1), by simp [S2]⟩
        invFun := fun x => x.val.2
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨⟨a, b⟩, hx⟩ => by
          apply Subtype.ext
          fin_cases a
          fin_cases b <;> rfl }
    rw [← Matrix.det_reindex_self e.symm]
    rw [Matrix.det_fin_two]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, e,
      Equiv.coe_fn_mk, Fin.isValue, ↓reduceIte, one_ne_zero]
    exact zmod2_sub_eq_add _ _
  have hne1 : ({(0, 0)} : Finset (Fin 1 × Fin 2)) ∉
      ({{(0, 1)}, {(0, 0), (0, 1)}} : Finset (Finset (Fin 1 × Fin 2))) := by decide
  have hne2 : ({(0, 1)} : Finset (Fin 1 × Fin 2)) ∉
      ({{(0, 0), (0, 1)}} : Finset (Finset (Fin 1 × Fin 2))) := by decide
  constructor
  · rintro ⟨U, hU, hsum⟩
    rw [(hU_eq U).mp hU, hfilt] at hsum
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton,
        hdet_single (0, 0), hdet_single (0, 1), hdet_pair] at hsum
    simpa [add_assoc] using hsum
  · intro hne
    refine ⟨{0}, ⟨0, by simp⟩, ?_⟩
    rw [hfilt, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton,
        hdet_single (0, 0), hdet_single (0, 1), hdet_pair]
    simpa [add_assoc] using hne

private noncomputable def dualEquivFun (K : Type) [Field K] [Algebra F K] [FiniteDimensional F K] :
    (K →ₗ[F] F) ≃ (Fin (Module.finrank F K) → F) :=
  let b := Module.finBasis F K
  { toFun := fun f i => f (b i)
    invFun := fun v => b.constr F v
    left_inv := fun f => b.ext (fun i => by simp)
    right_inv := fun v => by funext i; simp }

private lemma dual_card_eq {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Fintype K] [Fintype (K →ₗ[F] F)] :
    Fintype.card K = 2 ^ Module.finrank F K ∧
    Fintype.card (K →ₗ[F] F) = 2 ^ Module.finrank F K := by
  let b := Module.finBasis F K
  have hK : Fintype.card K = 2 ^ Module.finrank F K := by
    rw [Fintype.card_congr b.equivFun.toEquiv]
    simp [F]
  have hD : Fintype.card (K →ₗ[F] F) = 2 ^ Module.finrank F K := by
    rw [Fintype.card_congr (dualEquivFun K)]
    simp [F]
  exact ⟨hK, hD⟩

private def mulForm {K : Type} [Field K] [Algebra F K] (tr : K →ₗ[F] F) (r : K) : K →ₗ[F] F :=
  { toFun := fun x => tr (r * x)
    map_add' := fun x y => by rw [mul_add, map_add]
    map_smul' := fun c x => by simp only [RingHom.id_apply, mul_smul_comm, map_smul] }

private lemma mulForm_bijective {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    (tr : K →ₗ[F] F) (htr : tr ≠ 0) :
    Function.Bijective (mulForm tr) := by
  classical
  have : Finite K := Module.finite_of_finite F
  let : Fintype K := Fintype.ofFinite K
  let : Fintype (K →ₗ[F] F) := Fintype.ofEquiv _ (dualEquivFun K).symm
  have hinj : Function.Injective (mulForm tr) := by
    intro r1 r2 hEq
    by_contra hne
    have hr : r1 - r2 ≠ 0 := sub_ne_zero.mpr hne
    have hex : ∃ y : K, tr y ≠ 0 := by
      by_contra hall
      push Not at hall
      exact htr (LinearMap.ext hall)
    rcases hex with ⟨y, hy⟩
    have hv := LinearMap.congr_fun hEq ((r1 - r2)⁻¹ * y)
    dsimp only [mulForm, LinearMap.coe_mk, AddHom.coe_mk] at hv
    have hdiff : tr ((r1 - r2) * ((r1 - r2)⁻¹ * y)) = 0 := by
      rw [sub_mul, map_sub, hv, sub_self]
    rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul] at hdiff
    exact hy hdiff
  have hcard : Fintype.card K = Fintype.card (K →ₗ[F] F) := by
    have ⟨h1, h2⟩ := dual_card_eq (K := K)
    omega
  exact (Fintype.bijective_iff_injective_and_card (mulForm tr)).mpr ⟨hinj, hcard⟩

private lemma exists_uf_of_two_forms {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    (α β : K →ₗ[F] F) (hα : α ≠ 0) :
    ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[F] F)),
      ∀ x : K,
        let H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) F := fun i j => f i (x * u j)
        H (0, 0) (0, 0) + H (0, 1) (0, 1) +
        H (0, 0) (0, 0) * H (0, 1) (0, 1) + H (0, 0) (0, 1) * H (0, 1) (0, 0) =
        α x + β x + α x * β x := by
  classical
  have : Finite K := Module.finite_of_finite F
  rcases (mulForm_bijective α hα).2 β with ⟨r, hr⟩
  have hfrob_surj : Function.Surjective (fun y : K => y * y) :=
    Finite.injective_iff_surjective.mp char2_sq_inj
  rcases hfrob_surj r with ⟨γ, hγ⟩
  dsimp only at hγ
  refine ⟨fun p => if p.2 = 0 then 1 else γ,
          fun p => if p.2 = 0 then α else mulForm α (γ + 1), ?_⟩
  intro x
  dsimp only
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, mul_one]
  have hc : (mulForm α (γ + 1)) x = α (γ * x) + α x := by
    dsimp only [mulForm, LinearMap.coe_mk, AddHom.coe_mk]
    rw [add_mul, one_mul, map_add]
  have hd : (mulForm α (γ + 1)) (x * γ) = β x + α (γ * x) := by
    dsimp only [mulForm, LinearMap.coe_mk, AddHom.coe_mk]
    have hmul : (γ + 1) * (x * γ) = r * x + γ * x := by
      calc (γ + 1) * (x * γ) = (γ * γ) * x + γ * x := by ring
        _ = r * x + γ * x := by rw [hγ]
    rw [hmul, map_add]
    have hrx : α (r * x) = β x := LinearMap.congr_fun hr x
    rw [hrx]
  have hb : α (x * γ) = α (γ * x) := by rw [mul_comm]
  rw [hb, hc, hd]
  exact zmod2_quad_id (α x) (β x) (α (γ * x))

private lemma Q4_zero {K : Type} [Field K] [Algebra F K] (a b c d : K →ₗ[F] F) :
    Q4 a b c d 0 = 0 := by
  simp [Q4]

private lemma Q4_four_sum {K : Type} [Field K] [Algebra F K]
    (a b c d : K →ₗ[F] F) (w e1 e2 : K) :
    Q4 a b c d w + Q4 a b c d (w + e1) + Q4 a b c d (w + e2) + Q4 a b c d (w + e1 + e2) =
    a e1 * d e2 + a e2 * d e1 + b e1 * c e2 + b e2 * c e1 := by
  unfold Q4
  simp only [map_add]
  have h2 : (2 : F) = 0 := by decide
  have h4 : (4 : F) = 0 := by decide
  calc
    a w + d w + a w * d w + b w * c w +
      (a w + a e1 + (d w + d e1) + (a w + a e1) * (d w + d e1) + (b w + b e1) * (c w + c e1)) +
      (a w + a e2 + (d w + d e2) + (a w + a e2) * (d w + d e2) + (b w + b e2) * (c w + c e2)) +
      (a w + a e1 + a e2 + (d w + d e1 + d e2) +
        (a w + a e1 + a e2) * (d w + d e1 + d e2) + (b w + b e1 + b e2) * (c w + c e1 + c e2))
      = (a e1 * d e2 + a e2 * d e1 + b e1 * c e2 + b e2 * c e1) +
        (4 : F) * (a w + d w + a w * d w + b w * c w) +
        (2 : F) * (a e1 + d e1 + a e2 + d e2 + a w * d e1 + a e1 * d w + a e1 * d e1 +
                   b w * c e1 + b e1 * c w + b e1 * c e1 + a w * d e2 + a e2 * d w +
                   a e2 * d e2 + b w * c e2 + b e2 * c w + b e2 * c e2) := by ring
    _ = a e1 * d e2 + a e2 * d e1 + b e1 * c e2 + b e2 * c e1 := by
        rw [h4, h2]; ring

private lemma Q4_eq_zero_on_W {K : Type} [Field K] [Algebra F K]
    (a b c d : K →ₗ[F] F) (W : Submodule F K) (e1 e2 : K)
    (he1 : e1 ∉ W) (he2 : e2 ∉ W) (he12 : e1 + e2 ∉ W)
    (hWc : ∀ x : K, x ∉ W → Q4 a b c d x ≠ 0) :
    ∀ w ∈ W, Q4 a b c d w = 0 := by
  have h1 : Q4 a b c d e1 = 1 := zmod2_eq_one_of_ne_zero (hWc e1 he1)
  have h2 : Q4 a b c d e2 = 1 := zmod2_eq_one_of_ne_zero (hWc e2 he2)
  have h12 : Q4 a b c d (e1 + e2) = 1 := zmod2_eq_one_of_ne_zero (hWc (e1 + e2) he12)
  have hpol : a e1 * d e2 + a e2 * d e1 + b e1 * c e2 + b e2 * c e1 = 1 := by
    have h0 := Q4_four_sum a b c d 0 e1 e2
    simp only [zero_add, Q4_zero, h1, h2, h12] at h0
    have h111 : (1 : F) + 1 + 1 = 1 := by decide
    rw [h111] at h0
    exact h0.symm
  intro w hw
  have hw1 : w + e1 ∉ W := fun h => he1 (by simpa using W.sub_mem h hw)
  have hw2 : w + e2 ∉ W := fun h => he2 (by simpa using W.sub_mem h hw)
  have hw12 : w + e1 + e2 ∉ W := fun h => he12 (by
    have := W.sub_mem h hw
    simpa [add_assoc] using this)
  have hq1 : Q4 a b c d (w + e1) = 1 := zmod2_eq_one_of_ne_zero (hWc _ hw1)
  have hq2 : Q4 a b c d (w + e2) = 1 := zmod2_eq_one_of_ne_zero (hWc _ hw2)
  have hq12 : Q4 a b c d (w + e1 + e2) = 1 := zmod2_eq_one_of_ne_zero (hWc _ hw12)
  have hsum := Q4_four_sum a b c d w e1 e2
  rw [hq1, hq2, hq12, hpol] at hsum
  rcases zmod2_cases (Q4 a b c d w) with h0 | h1w
  · exact h0
  · rw [h1w] at hsum
    exact absurd hsum (by decide)

private def polyEval {k : ℕ} (c : Finset (Finset (Fin k))) (x : Fin k → F) : F :=
  ∑ I ∈ c, ∏ i ∈ I, x i

private lemma polyEval_symmDiff {k : ℕ} (c1 c2 : Finset (Finset (Fin k))) (x : Fin k → F) :
    polyEval (symmDiff c1 c2) x = polyEval c1 x + polyEval c2 x := by
  unfold polyEval
  have hd1 : Disjoint (c1 \ c2) (c1 ∩ c2) := Finset.disjoint_sdiff_inter c1 c2
  have hd2 : Disjoint (c2 \ c1) (c1 ∩ c2) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter c2 c1
  have hd3 : Disjoint (c1 \ c2) (c2 \ c1) :=
    Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)
  have hu1 : c1 = (c1 \ c2) ∪ (c1 ∩ c2) := (Finset.sdiff_union_inter c1 c2).symm
  have hu2 : c2 = (c2 \ c1) ∪ (c1 ∩ c2) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter c2 c1).symm
  have hu3 : symmDiff c1 c2 = (c1 \ c2) ∪ (c2 \ c1) := rfl
  have hs1 : ∑ I ∈ c1, ∏ i ∈ I, x i = (∑ I ∈ c1 \ c2, ∏ i ∈ I, x i) + (∑ I ∈ c1 ∩ c2, ∏ i ∈ I, x i) := by
    conv_lhs => rw [hu1]
    exact Finset.sum_union hd1
  have hs2 : ∑ I ∈ c2, ∏ i ∈ I, x i = (∑ I ∈ c2 \ c1, ∏ i ∈ I, x i) + (∑ I ∈ c1 ∩ c2, ∏ i ∈ I, x i) := by
    conv_lhs => rw [hu2]
    exact Finset.sum_union hd2
  rw [hu3, Finset.sum_union hd3, hs1, hs2]
  have hself : (∑ I ∈ c1 ∩ c2, ∏ i ∈ I, x i) + (∑ I ∈ c1 ∩ c2, ∏ i ∈ I, x i) = 0 :=
    zmod2_add_self _
  calc (∑ I ∈ c1 \ c2, ∏ i ∈ I, x i) + (∑ I ∈ c2 \ c1, ∏ i ∈ I, x i)
      = (∑ I ∈ c1 \ c2, ∏ i ∈ I, x i) + (∑ I ∈ c2 \ c1, ∏ i ∈ I, x i) +
        ((∑ I ∈ c1 ∩ c2, ∏ i ∈ I, x i) + (∑ I ∈ c1 ∩ c2, ∏ i ∈ I, x i)) := by rw [hself, add_zero]
    _ = (∑ I ∈ c1 \ c2, ∏ i ∈ I, x i) + (∑ I ∈ c1 ∩ c2, ∏ i ∈ I, x i) +
        ((∑ I ∈ c2 \ c1, ∏ i ∈ I, x i) + (∑ I ∈ c1 ∩ c2, ∏ i ∈ I, x i)) := by ring

private lemma poly_add_exists {k d : ℕ} {f g : (Fin k → F) → F}
    (hf : ∃ c : Finset (Finset (Fin k)), (∀ I ∈ c, I.card ≤ d) ∧ ∀ x, polyEval c x = f x)
    (hg : ∃ c : Finset (Finset (Fin k)), (∀ I ∈ c, I.card ≤ d) ∧ ∀ x, polyEval c x = g x) :
    ∃ c : Finset (Finset (Fin k)), (∀ I ∈ c, I.card ≤ d) ∧ ∀ x, polyEval c x = f x + g x := by
  rcases hf with ⟨c1, hd1, hf1⟩
  rcases hg with ⟨c2, hd2, hg2⟩
  refine ⟨symmDiff c1 c2, ?_, fun x => by rw [polyEval_symmDiff, hf1, hg2]⟩
  intro I hI
  rw [Finset.mem_symmDiff] at hI
  rcases hI with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact hd1 I h1
  · exact hd2 I h2

private lemma prod_union_zmod2 {k : ℕ} (I J : Finset (Fin k)) (x : Fin k → F) :
    (∏ i ∈ I, x i) * (∏ j ∈ J, x j) = ∏ t ∈ I ∪ J, x t := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_assoc, ih]
    by_cases hJ : a ∈ J
    · have haU : a ∈ s ∪ J := Finset.mem_union_right s hJ
      rw [Finset.insert_union, Finset.insert_eq_of_mem haU]
      rw [← Finset.mul_prod_erase (s ∪ J) (fun t => x t) haU]
      rw [← mul_assoc, zmod2_mul_self]
    · have haU : a ∉ s ∪ J := by simp [Finset.mem_union, ha, hJ]
      rw [Finset.insert_union, Finset.prod_insert haU]

private lemma poly_mul_exists {k d1 d2 : ℕ} {f g : (Fin k → F) → F}
    (hf : ∃ c : Finset (Finset (Fin k)), (∀ I ∈ c, I.card ≤ d1) ∧ ∀ x, polyEval c x = f x)
    (hg : ∃ c : Finset (Finset (Fin k)), (∀ I ∈ c, I.card ≤ d2) ∧ ∀ x, polyEval c x = g x) :
    ∃ c : Finset (Finset (Fin k)), (∀ I ∈ c, I.card ≤ d1 + d2) ∧ ∀ x, polyEval c x = f x * g x := by
  rcases hf with ⟨c1, hd1, hf1⟩
  rcases hg with ⟨c2, hd2, hg2⟩
  have hsingle : ∀ (I : Finset (Fin k)) (s2 : Finset (Finset (Fin k))),
      I.card ≤ d1 → (∀ J ∈ s2, J.card ≤ d2) →
      ∃ c : Finset (Finset (Fin k)), (∀ U ∈ c, U.card ≤ d1 + d2) ∧
        ∀ x, polyEval c x = (∏ i ∈ I, x i) * polyEval s2 x := by
    intro I s2 hI hs2
    induction s2 using Finset.induction_on with
    | empty =>
      refine ⟨∅, by simp, fun x => by simp [polyEval]⟩
    | insert J s hJs ih =>
      have hd2s : ∀ U ∈ s, U.card ≤ d2 := fun U hU => hs2 U (Finset.mem_insert_of_mem hU)
      rcases ih hd2s with ⟨cs, hcs_d, hcs_e⟩
      have hJ : J.card ≤ d2 := hs2 J (Finset.mem_insert_self J s)
      have hmono : ∃ c : Finset (Finset (Fin k)), (∀ U ∈ c, U.card ≤ d1 + d2) ∧
          ∀ x, polyEval c x = (∏ i ∈ I, x i) * (∏ j ∈ J, x j) := by
        refine ⟨{I ∪ J}, ?_, fun x => by simp [polyEval, prod_union_zmod2]⟩
        intro U hU
        rw [Finset.mem_singleton.mp hU]
        exact le_trans (Finset.card_union_le I J) (Nat.add_le_add hI hJ)
      rcases poly_add_exists hmono ⟨cs, hcs_d, hcs_e⟩ with ⟨c', hc'd, hc'e⟩
      refine ⟨c', hc'd, fun x => ?_⟩
      rw [hc'e x]; unfold polyEval; rw [Finset.sum_insert hJs, mul_add]
  have hboth : ∀ (s1 : Finset (Finset (Fin k))), (∀ I ∈ s1, I.card ≤ d1) →
      ∃ c : Finset (Finset (Fin k)), (∀ U ∈ c, U.card ≤ d1 + d2) ∧
        ∀ x, polyEval c x = polyEval s1 x * polyEval c2 x := by
    intro s1 hs1
    induction s1 using Finset.induction_on with
    | empty =>
      exact ⟨∅, by simp, fun x => by simp [polyEval]⟩
    | insert I s hIs ih =>
      have hd1s : ∀ U ∈ s, U.card ≤ d1 := fun U hU => hs1 U (Finset.mem_insert_of_mem hU)
      rcases ih hd1s with ⟨cs, hcs_d, hcs_e⟩
      rcases hsingle I c2 (hs1 I (Finset.mem_insert_self I s)) hd2 with ⟨cI, hcI_d, hcI_e⟩
      rcases poly_add_exists ⟨cI, hcI_d, hcI_e⟩ ⟨cs, hcs_d, hcs_e⟩ with ⟨c', hc'd, hc'e⟩
      refine ⟨c', hc'd, fun x => ?_⟩
      rw [hc'e x]; unfold polyEval; rw [Finset.sum_insert hIs, add_mul]
  rcases hboth c1 hd1 with ⟨c, hcd, hce⟩
  exact ⟨c, hcd, fun x => by rw [hce x, hf1 x, hg2 x]⟩

private lemma poly_const_exists {k : ℕ} (a : F) :
    ∃ c : Finset (Finset (Fin k)), (∀ I ∈ c, I.card ≤ 0) ∧ ∀ x, polyEval c x = a := by
  rcases zmod2_cases a with rfl | rfl
  · exact ⟨∅, by simp, fun x => by simp [polyEval]⟩
  · exact ⟨{∅}, by simp, fun x => by simp [polyEval]⟩

private lemma poly_linear_exists {k : ℕ} (L : (Fin k → F) →ₗ[F] F) :
    ∃ c : Finset (Finset (Fin k)), (∀ I ∈ c, I.card ≤ 1) ∧ ∀ x, polyEval c x = L x := by
  let S : Finset (Fin k) := Finset.univ.filter (fun i => L (Pi.single i 1) = 1)
  refine ⟨S.image (fun i => ({i} : Finset (Fin k))), ?_, ?_⟩
  · intro I hI
    rcases Finset.mem_image.mp hI with ⟨i, _, rfl⟩
    simp
  · intro x
    unfold polyEval
    rw [Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
    simp only [Finset.prod_singleton]
    have hx : x = ∑ i : Fin k, x i • Pi.single i (1 : F) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
      (fun i => L (Pi.single i 1) = 1)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i => ¬ L (Pi.single i 1) = 1),
        x i * L (Pi.single i 1) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hne : L (Pi.single i 1) ≠ 1 := (Finset.mem_filter.mp hi).2
      rcases zmod2_cases (L (Pi.single i 1)) with h0 | h1
      · rw [h0, mul_zero]
      · exact (hne h1).elim
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have h1 : L (Pi.single i 1) = 1 := (Finset.mem_filter.mp hi).2
    rw [h1, mul_one]

private lemma poly_weaken {k d1 d2 : ℕ} {f : (Fin k → F) → F} (h : d1 ≤ d2)
    (hf : ∃ c : Finset (Finset (Fin k)), (∀ I ∈ c, I.card ≤ d1) ∧ ∀ x, polyEval c x = f x) :
    ∃ c : Finset (Finset (Fin k)), (∀ I ∈ c, I.card ≤ d2) ∧ ∀ x, polyEval c x = f x := by
  rcases hf with ⟨c, hcd, hce⟩
  exact ⟨c, fun I hI => le_trans (hcd I hI) h, hce⟩

private lemma polyEval_weight_ge :
    ∀ (k d : ℕ) (c : Finset (Finset (Fin k))),
      (∀ I ∈ c, I.card ≤ d) →
      (∃ x : Fin k → F, polyEval c x ≠ 0) →
      2 ^ k ≤ 2 ^ d * (Finset.univ.filter (fun x : Fin k → F => polyEval c x ≠ 0)).card := by
  intro k
  induction k with
  | zero =>
    intro d c _ ⟨x0, hx0⟩
    have hpos : 0 < (Finset.univ.filter (fun x : Fin 0 → F => polyEval c x ≠ 0)).card :=
      Finset.card_pos.mpr ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩⟩
    have h2 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
    calc 2 ^ 0 = 1 := rfl
      _ ≤ 2 ^ d * 1 := by omega
      _ ≤ 2 ^ d * (Finset.univ.filter (fun x : Fin 0 → F => polyEval c x ≠ 0)).card :=
          Nat.mul_le_mul_left _ hpos
  | succ k ih =>
    intro d c hcd ⟨x0, hx0⟩
    let drop0 : Finset (Fin (k + 1)) → Finset (Fin k) :=
      fun I => Finset.univ.filter (fun i : Fin k => i.succ ∈ I)
    let lift0 : Finset (Fin k) → Finset (Fin (k + 1)) :=
      fun J => J.map ⟨Fin.succ, Fin.succ_injective k⟩
    have hmem_drop0 : ∀ I (i : Fin k), i ∈ drop0 I ↔ i.succ ∈ I := by
      intro I i; simp [drop0]
    have hlift_drop_not0 : ∀ I, (0 : Fin (k + 1)) ∉ I → lift0 (drop0 I) = I := by
      intro I h0
      ext t
      refine Fin.cases ?_ (fun i => ?_) t
      · simp [lift0, h0]
      · simp [lift0, drop0]
    have hlift_drop_mem0 : ∀ I, (0 : Fin (k + 1)) ∈ I → insert 0 (lift0 (drop0 I)) = I := by
      intro I h0
      ext t
      refine Fin.cases ?_ (fun i => ?_) t
      · simp [h0]
      · simp [lift0, drop0]
    have h0_not_lift : ∀ J, (0 : Fin (k + 1)) ∉ lift0 J := by
      intro J; simp [lift0]
    let c0 := (c.filter (fun I => (0 : Fin (k + 1)) ∉ I)).image drop0
    let c1 := (c.filter (fun I => (0 : Fin (k + 1)) ∈ I)).image drop0
    have hc0_deg : ∀ J ∈ c0, J.card ≤ d := by
      intro J hJ
      rcases Finset.mem_image.mp hJ with ⟨I, hI, rfl⟩
      rcases Finset.mem_filter.mp hI with ⟨hIc, h0I⟩
      have hcard : (drop0 I).card = I.card := by
        conv_rhs => rw [← hlift_drop_not0 I h0I]
        dsimp only [lift0]; rw [Finset.card_map]
      rw [hcard]; exact hcd I hIc
    have hc1_deg : ∀ J ∈ c1, J.card + 1 ≤ d := by
      intro J hJ
      rcases Finset.mem_image.mp hJ with ⟨I, hI, rfl⟩
      rcases Finset.mem_filter.mp hI with ⟨hIc, h0I⟩
      have hcard : (drop0 I).card + 1 = I.card := by
        conv_rhs => rw [← hlift_drop_mem0 I h0I]
        rw [Finset.card_insert_of_notMem (h0_not_lift _)]
        dsimp only [lift0]; rw [Finset.card_map]
      rw [hcard]; exact hcd I hIc
    have hsplit_eval : ∀ (a : F) (y : Fin k → F),
        polyEval c (Fin.cons a y) = polyEval c0 y + a * polyEval c1 y := by
      intro a y
      unfold polyEval
      rw [← Finset.sum_filter_add_sum_filter_not c (fun I => (0 : Fin (k + 1)) ∈ I)]
      rw [add_comm]
      congr 1
      · rw [Finset.sum_image (by
          intro I1 hI1 I2 hI2 hEq
          have h1 := (Finset.mem_filter.mp hI1).2
          have h2 := (Finset.mem_filter.mp hI2).2
          rw [← hlift_drop_not0 I1 h1, ← hlift_drop_not0 I2 h2, hEq])]
        refine Finset.sum_congr rfl (fun I hI => ?_)
        have h0I := (Finset.mem_filter.mp hI).2
        conv_lhs => rw [← hlift_drop_not0 I h0I]
        simp [lift0]
      · rw [Finset.sum_image (by
          intro I1 hI1 I2 hI2 hEq
          have h1 := (Finset.mem_filter.mp hI1).2
          have h2 := (Finset.mem_filter.mp hI2).2
          rw [← hlift_drop_mem0 I1 h1, ← hlift_drop_mem0 I2 h2, hEq])]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun I hI => ?_)
        have h0I := (Finset.mem_filter.mp hI).2
        conv_lhs => rw [← hlift_drop_mem0 I h0I]
        rw [Finset.prod_insert (h0_not_lift _)]
        simp [lift0]
    let S0 := Finset.univ.filter (fun y : Fin k → F => polyEval c0 y ≠ 0)
    let S1 := Finset.univ.filter (fun y : Fin k → F => polyEval (symmDiff c0 c1) y ≠ 0)
    have hcard_split : (Finset.univ.filter (fun x : Fin (k + 1) → F => polyEval c x ≠ 0)).card =
        S0.card + S1.card := by
      let eCons : F × (Fin k → F) ≃ (Fin (k + 1) → F) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun x => (x 0, fun i => x i.succ)
          left_inv := fun ⟨a, y⟩ => by ext <;> simp
          right_inv := fun x => by
            ext t; refine Fin.cases ?_ (fun i => ?_) t <;> simp }
      let T := Finset.univ.filter (fun p : F × (Fin k → F) => polyEval c (eCons p) ≠ 0)
      have hcardT : (Finset.univ.filter (fun x : Fin (k + 1) → F => polyEval c x ≠ 0)).card = T.card := by
        refine Finset.card_bij (fun x _ => eCons.symm x) ?_ ?_ ?_
        · intro x hx
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, eCons.apply_symm_apply] at hx ⊢
          exact hx
        · intro x1 _ x2 _ hEq; exact eCons.symm.injective hEq
        · intro p hp
          refine ⟨eCons p, ?_, eCons.symm_apply_apply p⟩
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
      have hT_eq : T = S0.image (fun y => ((0 : F), y)) ∪ S1.image (fun y => ((1 : F), y)) := by
        ext ⟨a, y⟩
        simp only [T, S0, S1, eCons, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
        rcases zmod2_cases a with rfl | rfl
        · simp [hsplit_eval]
        · simp [hsplit_eval, polyEval_symmDiff]
      have hdisj : Disjoint (S0.image (fun y => ((0 : F), y))) (S1.image (fun y => ((1 : F), y))) := by
        rw [Finset.disjoint_left]
        intro p hp0 hp1
        rcases Finset.mem_image.mp hp0 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp1 with ⟨_, _, hEq⟩
        exact absurd (Prod.mk.inj hEq).1.symm (by decide)
      rw [hcardT, hT_eq, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    rw [hcard_split]
    have hsym_deg : ∀ J ∈ symmDiff c0 c1, J.card ≤ d := by
      intro J hJ
      rw [Finset.mem_symmDiff] at hJ
      rcases hJ with ⟨h0, _⟩ | ⟨h1, _⟩
      · exact hc0_deg J h0
      · have := hc1_deg J h1; omega
    by_cases h0ne : ∃ y, polyEval c0 y ≠ 0
    · by_cases h1ne : ∃ y, polyEval (symmDiff c0 c1) y ≠ 0
      · have hb0 := ih d c0 hc0_deg h0ne
        have hb1 := ih d (symmDiff c0 c1) hsym_deg h1ne
        change 2 ^ k ≤ 2 ^ d * S0.card at hb0
        change 2 ^ k ≤ 2 ^ d * S1.card at hb1
        calc 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
          _ ≤ 2 ^ d * S0.card + 2 ^ d * S1.card := Nat.add_le_add hb0 hb1
          _ = 2 ^ d * (S0.card + S1.card) := (Nat.mul_add _ _ _).symm
      · push Not at h1ne
        have heq_c0_c1 : ∀ y, polyEval c0 y = polyEval c1 y := by
          intro y
          have h := h1ne y
          rw [polyEval_symmDiff] at h
          calc polyEval c0 y = (polyEval c0 y + polyEval c1 y) + polyEval c1 y := by
                rw [add_assoc, zmod2_add_self, add_zero]
            _ = polyEval c1 y := by rw [h, zero_add]
        have hc1_ne : ∃ y, polyEval c1 y ≠ 0 := by
          rcases h0ne with ⟨y, hy⟩; exact ⟨y, by rw [← heq_c0_c1]; exact hy⟩
        have hc1_nonempty : c1.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rcases hc1_ne with ⟨y, hy⟩
          simp [polyEval, hemp] at hy
        rcases hc1_nonempty with ⟨J0, hJ0⟩
        have hdpos : 1 ≤ d := by have := hc1_deg J0 hJ0; omega
        have hb1 := ih (d - 1) c1 (fun J hJ => by have := hc1_deg J hJ; omega) hc1_ne
        have hS0_eq : S0 = Finset.univ.filter (fun y : Fin k → F => polyEval c1 y ≠ 0) := by
          ext y; simp [S0, heq_c0_c1]
        rw [← hS0_eq] at hb1
        have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
        calc 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          _ ≤ 2 * (2 ^ (d - 1) * S0.card) := Nat.mul_le_mul_left 2 hb1
          _ = 2 ^ d * S0.card := by rw [← mul_assoc, ← h2d]
          _ ≤ 2 ^ d * (S0.card + S1.card) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    · push Not at h0ne
      have heq_s1_c1 : ∀ y, polyEval (symmDiff c0 c1) y = polyEval c1 y := by
        intro y; rw [polyEval_symmDiff, h0ne y, zero_add]
      have hx0_cons : x0 = Fin.cons (x0 0) (fun i => x0 i.succ) := by
        ext t; refine Fin.cases ?_ (fun i => ?_) t <;> simp
      have hc1_ne : ∃ y, polyEval c1 y ≠ 0 := by
        refine ⟨fun i => x0 i.succ, ?_⟩
        intro hz
        apply hx0
        rw [hx0_cons, hsplit_eval, h0ne, hz, mul_zero, add_zero]
      have hc1_nonempty : c1.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rcases hc1_ne with ⟨y, hy⟩
        simp [polyEval, hemp] at hy
      rcases hc1_nonempty with ⟨J0, hJ0⟩
      have hdpos : 1 ≤ d := by have := hc1_deg J0 hJ0; omega
      have hb1 := ih (d - 1) c1 (fun J hJ => by have := hc1_deg J hJ; omega) hc1_ne
      have hS1_eq : S1 = Finset.univ.filter (fun y : Fin k → F => polyEval c1 y ≠ 0) := by
        ext y; simp [S1, heq_s1_c1]
      rw [← hS1_eq] at hb1
      have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
      calc 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        _ ≤ 2 * (2 ^ (d - 1) * S1.card) := Nat.mul_le_mul_left 2 hb1
        _ = 2 ^ d * S1.card := by rw [← mul_assoc, ← h2d]
        _ ≤ 2 ^ d * (S0.card + S1.card) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

private lemma Q4_diff_weight_ge {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Fintype K] [DecidableEq K]
    (a1 b1 c1 d1 a2 b2 c2 d2 : K →ₗ[F] F)
    (hex : ∃ x : K, Q4 a1 b1 c1 d1 x ≠ 0 ∧ Q4 a2 b2 c2 d2 x = 0) :
    2 ^ Module.finrank F K ≤
      16 * (Finset.univ.filter (fun x : K => Q4 a1 b1 c1 d1 x ≠ 0 ∧ Q4 a2 b2 c2 d2 x = 0)).card := by
  let k := Module.finrank F K
  let b := Module.finBasis F K
  let e : (Fin k → F) ≃ₗ[F] K := b.equivFun.symm
  have hQ_deg2 : ∀ (a b' c d : K →ₗ[F] F),
      ∃ p : Finset (Finset (Fin k)), (∀ I ∈ p, I.card ≤ 2) ∧
        ∀ y : Fin k → F, polyEval p y = Q4 a b' c d (e y) := by
    intro a b' c d
    have ha := poly_linear_exists (a.comp e.toLinearMap)
    have hb' := poly_linear_exists (b'.comp e.toLinearMap)
    have hc := poly_linear_exists (c.comp e.toLinearMap)
    have hd := poly_linear_exists (d.comp e.toLinearMap)
    have had := poly_mul_exists ha hd
    have hbc := poly_mul_exists hb' hc
    have h1 := poly_add_exists (poly_weaken (show 1 ≤ 2 by omega) ha) (poly_weaken (show 1 ≤ 2 by omega) hd)
    have h2 := poly_add_exists h1 had
    rcases poly_add_exists h2 hbc with ⟨p, hpd, hpe⟩
    refine ⟨p, hpd, fun y => ?_⟩
    simpa [Q4] using hpe y
  have h1 := hQ_deg2 a1 b1 c1 d1
  have h2 := poly_add_exists (poly_weaken (show 0 ≤ 2 by omega) (poly_const_exists (k := k) 1))
    (hQ_deg2 a2 b2 c2 d2)
  rcases poly_mul_exists h1 h2 with ⟨p, hpd, hpe⟩
  have hiff : ∀ y : Fin k → F,
      polyEval p y ≠ 0 ↔ Q4 a1 b1 c1 d1 (e y) ≠ 0 ∧ Q4 a2 b2 c2 d2 (e y) = 0 := by
    intro y
    rw [hpe y]
    rcases zmod2_cases (Q4 a1 b1 c1 d1 (e y)) with hq1 | hq1 <;>
    rcases zmod2_cases (Q4 a2 b2 c2 d2 (e y)) with hq2 | hq2 <;>
    (rw [hq1, hq2]; decide)
  have hex' : ∃ y : Fin k → F, polyEval p y ≠ 0 := by
    rcases hex with ⟨x, hx1, hx2⟩
    refine ⟨e.symm x, (hiff _).mpr ?_⟩
    rw [e.apply_symm_apply]
    exact ⟨hx1, hx2⟩
  have hw := polyEval_weight_ge k 4 p hpd hex'
  have hcard : (Finset.univ.filter (fun y : Fin k → F => polyEval p y ≠ 0)).card =
      (Finset.univ.filter (fun x : K => Q4 a1 b1 c1 d1 x ≠ 0 ∧ Q4 a2 b2 c2 d2 x = 0)).card := by
    refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact (hiff y).mp hy
    · intro y1 _ y2 _ hEq; exact e.injective hEq
    · intro x hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hiff, e.apply_symm_apply]
      exact hx
  rw [hcard] at hw
  simpa using hw

private lemma descFactorial_ineq (N M : ℕ) (hMN : M ≤ N) :
    ∀ j : ℕ, N ^ j * M.descFactorial j ≤ M ^ j * N.descFactorial j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
    have hstep : N * (M - j) ≤ M * (N - j) := by
      by_cases hj : j ≤ M
      · have hjN : j ≤ N := le_trans hj hMN
        zify [hj, hjN]
        nlinarith
      · have h0 : M - j = 0 := by omega
        rw [h0, mul_zero]; exact Nat.zero_le _
    calc (N ^ j * N) * ((M - j) * M.descFactorial j)
        = (N ^ j * M.descFactorial j) * (N * (M - j)) := by ring
      _ ≤ (M ^ j * N.descFactorial j) * (M * (N - j)) := Nat.mul_le_mul ih hstep
      _ = (M ^ j * M) * ((N - j) * N.descFactorial j) := by ring

private lemma choose_ratio_ineq (N M j : ℕ) (hMN : M ≤ N) :
    N ^ j * M.choose j ≤ M ^ j * N.choose j := by
  have h := descFactorial_ineq N M hMN j
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  have hfac : 0 < j.factorial := Nat.factorial_pos j
  have h' : j.factorial * (N ^ j * M.choose j) ≤ j.factorial * (M ^ j * N.choose j) := by
    calc j.factorial * (N ^ j * M.choose j) = N ^ j * (j.factorial * M.choose j) := by ring
      _ ≤ M ^ j * (j.factorial * N.choose j) := h
      _ = j.factorial * (M ^ j * N.choose j) := by ring
  exact Nat.le_of_mul_le_mul_left h' hfac

private lemma sum_pow_sdiff_powersetCard {α : Type*} [DecidableEq α]
    (A D : Finset α) (hDA : D ⊆ A) (m : ℕ) (hm : m ≤ A.card) :
    ∑ U ∈ A.powersetCard m, 2 ^ (U \ D).card =
      ∑ j ∈ Finset.range (m + 1), (A \ D).card.choose j * (A.card - j).choose (m - j) := by
  have hpow : ∀ U ∈ A.powersetCard m,
      2 ^ (U \ D).card = ((A \ D).powerset.filter (fun B => B ⊆ U)).card := by
    intro U hU
    have hUA : U ⊆ A := (Finset.mem_powersetCard.mp hU).1
    have heq : (A \ D).powerset.filter (fun B => B ⊆ U) = (U \ D).powerset := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hBAD, hBU⟩ x hx
        exact Finset.mem_sdiff.mpr ⟨hBU hx, (Finset.mem_sdiff.mp (hBAD hx)).2⟩
      · intro hBUD
        exact ⟨fun x hx => Finset.mem_sdiff.mpr ⟨hUA (Finset.mem_sdiff.mp (hBUD hx)).1,
                                                (Finset.mem_sdiff.mp (hBUD hx)).2⟩,
               fun x hx => (Finset.mem_sdiff.mp (hBUD hx)).1⟩
    rw [heq, Finset.card_powerset]
  rw [Finset.sum_congr rfl hpow]
  have hswap :
      ∑ U ∈ A.powersetCard m, ((A \ D).powerset.filter (fun B => B ⊆ U)).card =
      ∑ B ∈ (A \ D).powerset, ((A.powersetCard m).filter (fun U => B ⊆ U)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hswap]
  have hfiber : ∀ B ∈ (A \ D).powerset,
      ((A.powersetCard m).filter (fun U => B ⊆ U)).card =
        if B.card ≤ m then (A.card - B.card).choose (m - B.card) else 0 := by
    intro B hB
    have hBA : B ⊆ A := le_trans (Finset.mem_powerset.mp hB) Finset.sdiff_subset
    split_ifs with hBm
    · have hcard_sdiff : (A \ B).card = A.card - B.card := Finset.card_sdiff_of_subset hBA
      rw [← hcard_sdiff, ← Finset.card_powersetCard]
      refine Finset.card_bij (fun U _ => U \ B) ?_ ?_ ?_
      · intro U hU
        rcases Finset.mem_filter.mp hU with ⟨hUm, hBU⟩
        rcases Finset.mem_powersetCard.mp hUm with ⟨hUA, hUcard⟩
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨hUA (Finset.mem_sdiff.mp hx).1,
                                                 (Finset.mem_sdiff.mp hx).2⟩, ?_⟩
        rw [Finset.card_sdiff_of_subset hBU, hUcard]
      · intro U1 hU1 U2 hU2 hEq
        have hB1 : B ⊆ U1 := (Finset.mem_filter.mp hU1).2
        have hB2 : B ⊆ U2 := (Finset.mem_filter.mp hU2).2
        rw [← Finset.sdiff_union_of_subset hB1, ← Finset.sdiff_union_of_subset hB2, hEq]
      · intro V hV
        rcases Finset.mem_powersetCard.mp hV with ⟨hVAB, hVcard⟩
        have hdisj : Disjoint V B := Finset.disjoint_left.mpr (fun x hx => (Finset.mem_sdiff.mp (hVAB hx)).2)
        refine ⟨V ∪ B, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.union_subset (le_trans hVAB Finset.sdiff_subset) hBA, ?_⟩,
                  Finset.subset_union_right⟩
          rw [Finset.card_union_of_disjoint hdisj, hVcard]
          omega
        · rw [Finset.union_sdiff_cancel_right hdisj]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro U hU hBU
      have hUcard := (Finset.mem_powersetCard.mp hU).2
      have := Finset.card_le_card hBU
      omega
  rw [Finset.sum_congr rfl hfiber]
  have hpart :
      ∑ B ∈ (A \ D).powerset, (if B.card ≤ m then (A.card - B.card).choose (m - B.card) else 0) =
      ∑ j ∈ Finset.range (m + 1),
        ∑ B ∈ (A \ D).powersetCard j, (A.card - j).choose (m - j) := by
    have hfilt_eq :
        ∑ B ∈ (A \ D).powerset, (if B.card ≤ m then (A.card - B.card).choose (m - B.card) else 0) =
        ∑ B ∈ (A \ D).powerset.filter (fun B => B.card ≤ m), (A.card - B.card).choose (m - B.card) := by
      rw [Finset.sum_filter]
    rw [hfilt_eq]
    have hbiU : (A \ D).powerset.filter (fun B => B.card ≤ m) =
        (Finset.range (m + 1)).biUnion (fun j => (A \ D).powersetCard j) := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hB, hcard⟩; exact ⟨B.card, by omega, hB, rfl⟩
      · rintro ⟨j, hj, hB, rfl⟩; exact ⟨hB, by omega⟩
    rw [hbiU, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun B hB => ?_))
      rw [(Finset.mem_powersetCard.mp hB).2]
    · intro j1 _ j2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro B h1 h2
      have c1 := (Finset.mem_powersetCard.mp h1).2
      have c2 := (Finset.mem_powersetCard.mp h2).2
      exact hne (c1.symm.trans c2)
  rw [hpart]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]

private lemma choose_mul_eq (n k s : ℕ) (hkn : k ≤ n) (hsk : s ≤ k) :
    n.choose k * k.choose s = n.choose s * (n - s).choose (k - s) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hkn
  have h2 := Nat.choose_mul_factorial_mul_factorial hsk
  have h3 := Nat.choose_mul_factorial_mul_factorial (le_trans hsk hkn)
  have h4 := Nat.choose_mul_factorial_mul_factorial (show k - s ≤ n - s by omega)
  have hsub : n - s - (k - s) = n - k := by omega
  rw [hsub] at h4
  have hpos : 0 < s.factorial * (k - s).factorial * (n - k).factorial :=
    mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (n.choose k * k.choose s) * (s.factorial * (k - s).factorial * (n - k).factorial)
      = n.choose k * (k.choose s * s.factorial * (k - s).factorial) * (n - k).factorial := by ring
    _ = n.choose k * k.factorial * (n - k).factorial := by rw [h2]
    _ = n.factorial := h1
    _ = n.choose s * s.factorial * (n - s).factorial := h3.symm
    _ = n.choose s * s.factorial * ((n - s).choose (k - s) * (k - s).factorial * (n - k).factorial) := by rw [← h4]
    _ = (n.choose s * (n - s).choose (k - s)) * (s.factorial * (k - s).factorial * (n - k).factorial) := by ring

private lemma hypergeom_exp_bound {α : Type*} [DecidableEq α]
    (A D : Finset α) (hDA : D ⊆ A) (m : ℕ) (hm : m ≤ A.card) (hApos : 0 < A.card)
    (hdens : A.card ≤ 16 * D.card) :
    16 ^ m * ∑ U ∈ A.powersetCard m, 2 ^ (U \ D).card ≤ 31 ^ m * A.card.choose m := by
  let N := A.card
  let M := (A \ D).card
  have hMN : M ≤ N := Finset.card_le_card Finset.sdiff_subset
  have hM_eq : M = N - D.card := Finset.card_sdiff_of_subset hDA
  have hD_le : D.card ≤ N := Finset.card_le_card hDA
  have hsum := sum_pow_sdiff_powersetCard A D hDA m hm
  change ∑ U ∈ A.powersetCard m, 2 ^ (U \ D).card =
      ∑ j ∈ Finset.range (m + 1), M.choose j * (N - j).choose (m - j) at hsum
  have hterm : ∀ j ∈ Finset.range (m + 1),
      N ^ m * (M.choose j * (N - j).choose (m - j)) ≤
        N.choose m * (m.choose j * M ^ j * N ^ (m - j)) := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hNm : N ^ m = N ^ j * N ^ (m - j) := by rw [← pow_add]; congr 1; omega
    have hch : N.choose m * m.choose j = N.choose j * (N - j).choose (m - j) :=
      choose_mul_eq N m j hm hjm
    have hrat := choose_ratio_ineq N M j hMN
    calc N ^ m * (M.choose j * (N - j).choose (m - j))
        = (N ^ j * M.choose j) * ((N - j).choose (m - j) * N ^ (m - j)) := by rw [hNm]; ring
      _ ≤ (M ^ j * N.choose j) * ((N - j).choose (m - j) * N ^ (m - j)) :=
          Nat.mul_le_mul_right _ hrat
      _ = (N.choose j * (N - j).choose (m - j)) * M ^ j * N ^ (m - j) := by ring
      _ = (N.choose m * m.choose j) * M ^ j * N ^ (m - j) := by rw [hch]
      _ = N.choose m * (m.choose j * M ^ j * N ^ (m - j)) := by ring
  have hNm_sum : N ^ m * ∑ U ∈ A.powersetCard m, 2 ^ (U \ D).card ≤
      N.choose m * (M + N) ^ m := by
    rw [hsum, Finset.mul_sum]
    calc ∑ j ∈ Finset.range (m + 1), N ^ m * (M.choose j * (N - j).choose (m - j))
        ≤ ∑ j ∈ Finset.range (m + 1), N.choose m * (m.choose j * M ^ j * N ^ (m - j)) :=
          Finset.sum_le_sum hterm
      _ = N.choose m * ∑ j ∈ Finset.range (m + 1), M ^ j * N ^ (m - j) * m.choose j := by
          rw [← Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = N.choose m * (M + N) ^ m := by
          congr 1; rw [add_pow]; simp
  have h16MN : 16 * (M + N) ≤ 31 * N := by omega
  have hmul : N ^ m * (16 ^ m * ∑ U ∈ A.powersetCard m, 2 ^ (U \ D).card) ≤
      N ^ m * (31 ^ m * N.choose m) := by
    calc N ^ m * (16 ^ m * ∑ U ∈ A.powersetCard m, 2 ^ (U \ D).card)
        = 16 ^ m * (N ^ m * ∑ U ∈ A.powersetCard m, 2 ^ (U \ D).card) := by ring
      _ ≤ 16 ^ m * (N.choose m * (M + N) ^ m) := Nat.mul_le_mul_left _ hNm_sum
      _ = N.choose m * (16 * (M + N)) ^ m := by rw [mul_pow]; ring
      _ ≤ N.choose m * (31 * N) ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h16MN m)
      _ = N ^ m * (31 ^ m * N.choose m) := by rw [mul_pow]; ring
  exact Nat.le_of_mul_le_mul_left hmul (pow_pos hApos m)

private lemma hypergeom_miss_bound {α : Type*} [DecidableEq α]
    (A D : Finset α) (hDA : D ⊆ A) (m e : ℕ) (hm : m ≤ A.card) (he : e ≤ m) (hApos : 0 < A.card)
    (hdens : A.card ≤ 16 * D.card) :
    32 ^ m * ((A.powersetCard m).filter (fun U => (U ∩ D).card ≤ e)).card ≤
      2 ^ e * 31 ^ m * A.card.choose m := by
  have hexp := hypergeom_exp_bound A D hDA m hm hApos hdens
  let Bad := (A.powersetCard m).filter (fun U => (U ∩ D).card ≤ e)
  have hmarkov : 2 ^ (m - e) * Bad.card ≤ ∑ U ∈ A.powersetCard m, 2 ^ (U \ D).card := by
    calc 2 ^ (m - e) * Bad.card
        = ∑ _U ∈ Bad, 2 ^ (m - e) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ U ∈ Bad, 2 ^ (U \ D).card := by
          refine Finset.sum_le_sum (fun U hU => ?_)
          have hUm : U.card = m := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).2
          have hUe : (U ∩ D).card ≤ e := (Finset.mem_filter.mp hU).2
          have hsumU : (U \ D).card + (U ∩ D).card = U.card := Finset.card_sdiff_add_card_inter U D
          exact Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ ∑ U ∈ A.powersetCard m, 2 ^ (U \ D).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h2m : 2 ^ e * 2 ^ (m - e) = 2 ^ m := by rw [← pow_add]; congr 1; omega
  have h32 : 32 ^ m = 16 ^ m * 2 ^ m := by rw [← mul_pow]; rfl
  calc 32 ^ m * Bad.card
      = 16 ^ m * (2 ^ m * Bad.card) := by rw [h32]; ring
    _ = 16 ^ m * (2 ^ e * (2 ^ (m - e) * Bad.card)) := by rw [← h2m]; ring
    _ = 2 ^ e * (16 ^ m * (2 ^ (m - e) * Bad.card)) := by ring
    _ ≤ 2 ^ e * (16 ^ m * ∑ U ∈ A.powersetCard m, 2 ^ (U \ D).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmarkov)
    _ ≤ 2 ^ e * (31 ^ m * A.card.choose m) := Nat.mul_le_mul_left _ hexp
    _ = 2 ^ e * 31 ^ m * A.card.choose m := by ring

private lemma const_31_32_lt : 64 * 31 ^ 192 < 32 ^ 192 := by decide

private lemma prob_budget_lt (k e : ℕ) (hk : 1 ≤ k) :
    2 ^ (6 * k) * 2 ^ e * 31 ^ (192 * (k + e)) < 32 ^ (192 * (k + e)) := by
  have hpow : 2 ^ (6 * k) * 2 ^ e ≤ 64 ^ (k + e) := by
    have h64 : 64 ^ (k + e) = 2 ^ (6 * (k + e)) := by
      have : (64 : ℕ) = 2 ^ 6 := by decide
      rw [this, ← pow_mul]
    rw [h64, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hpos : 1 ≤ k + e := by omega
  calc 2 ^ (6 * k) * 2 ^ e * 31 ^ (192 * (k + e))
      ≤ 64 ^ (k + e) * 31 ^ (192 * (k + e)) := Nat.mul_le_mul_right _ hpow
    _ = (64 * 31 ^ 192) ^ (k + e) := by rw [mul_pow, ← pow_mul]
    _ < (32 ^ 192) ^ (k + e) := Nat.pow_lt_pow_left const_31_32_lt (by omega)
    _ = 32 ^ (192 * (k + e)) := by rw [← pow_mul]

private def bt16 (m : Fin 16) (i : ℕ) : Bool := m.val.testBit i

private def xor16 (u v : Fin 16) : Fin 16 :=
  ⟨(u.val ^^^ v.val) % 16, Nat.mod_lt _ (by omega)⟩

private def dot16 (m x : Fin 16) : Bool :=
  xor (xor (bt16 m 0 && bt16 x 0) (bt16 m 1 && bt16 x 1))
      (xor (bt16 m 2 && bt16 x 2) (bt16 m 3 && bt16 x 3))

private def q0b (x : Fin 16) : Bool :=
  let a := bt16 x 0; let b := bt16 x 1; let c := bt16 x 2; let d := bt16 x 3
  xor (xor a d) (xor (a && d) (b && c))

private def q4b (ma mb mc md x : Fin 16) : Bool :=
  let a := dot16 ma x; let b := dot16 mb x; let c := dot16 mc x; let d := dot16 md x
  xor (xor a d) (xor (a && d) (b && c))

private def q0F (v : Fin 4 → F) : F :=
  v 0 + v 3 + v 0 * v 3 + v 1 * v 2

private def e16 : (Fin 4 → F) ≃ Fin 16 where
  toFun v :=
    ⟨(if v 0 = 1 then 1 else 0) + (if v 1 = 1 then 2 else 0) +
     (if v 2 = 1 then 4 else 0) + (if v 3 = 1 then 8 else 0), by
      split_ifs <;> omega⟩
  invFun m i := if bt16 m i.val then 1 else 0
  left_inv v := by
    ext i
    have h0 := zmod2_cases (v 0)
    have h1 := zmod2_cases (v 1)
    have h2 := zmod2_cases (v 2)
    have h3 := zmod2_cases (v 3)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    fin_cases i <;> simp [bt16, h0, h1, h2, h3] <;> decide
  right_inv m := by
    fin_cases m <;> decide

private lemma e16_zero : e16 0 = 0 := by
  apply Fin.ext; simp [e16]

private lemma e16_add (u v : Fin 4 → F) : e16 (u + v) = xor16 (e16 u) (e16 v) := by
  have hu : u = e16.symm (e16 u) := (e16.symm_apply_apply u).symm
  have hv : v = e16.symm (e16 v) := (e16.symm_apply_apply v).symm
  rw [hu, hv]
  generalize e16 u = a
  generalize e16 v = b
  rw [e16.apply_symm_apply, e16.apply_symm_apply]
  fin_cases a <;> fin_cases b <;> decide

private lemma q0F_iff_q0b (v : Fin 4 → F) : q0F v = 0 ↔ q0b (e16 v) = false := by
  have hv : v = e16.symm (e16 v) := (e16.symm_apply_apply v).symm
  rw [hv]
  generalize e16 v = a
  rw [e16.apply_symm_apply]
  fin_cases a <;> decide

private lemma q0b_no_subspace2 :
    ∀ u v : Fin 16, u ≠ 0 → v ≠ 0 → u ≠ v →
      q0b u = false → q0b v = false → q0b (xor16 u v) = true := by decide

private def checkSubList (L : List (Fin 16)) : Bool :=
  let Z := L.filter (fun x => !q0b x)
  decide (3 * L.length ≤ 8 * Z.length) ||
  (decide (4 * Z.length = L.length) && Z.all (fun u => Z.all (fun v => !q0b (xor16 u v))))

private lemma checkSub1 : ∀ u : Fin 16, u ≠ 0 → checkSubList [0, u] = true := by decide

private lemma checkSub2 : ∀ u v : Fin 16, u ≠ 0 → v ≠ 0 → u ≠ v →
    checkSubList [0, u, v, xor16 u v] = true := by decide

private lemma checkSub3 : ∀ w : Fin 16, w ≠ 0 →
    checkSubList ((List.finRange 16).filter (fun x => !dot16 w x)) = true := by decide

private lemma checkSub4 : checkSubList (List.finRange 16) = true := by decide

private lemma q0F_subspace_dichotomy (R : Submodule F (Fin 4 → F)) [Fintype R] :
    let Z := Finset.univ.filter (fun v : R => q0F v.1 = 0)
    3 * Fintype.card R ≤ 8 * Z.card ∨
      (4 * Z.card = Fintype.card R ∧
       ∀ u v : R, q0F u.1 = 0 → q0F v.1 = 0 → q0F (u.1 + v.1) = 0) := by
  classical
  dsimp only
  have hdim_le : Module.finrank F R ≤ 4 := by
    calc Module.finrank F R ≤ Module.finrank F (Fin 4 → F) := Submodule.finrank_le R
      _ = 4 := by simp
  have hfromList : ∀ (L : List (Fin 16)), L.Nodup →
      (∀ x : Fin 16, x ∈ L ↔ e16.symm x ∈ R) →
      checkSubList L = true →
      3 * Fintype.card R ≤ 8 * (Finset.univ.filter (fun v : R => q0F v.1 = 0)).card ∨
        (4 * (Finset.univ.filter (fun v : R => q0F v.1 = 0)).card = Fintype.card R ∧
         ∀ u v : R, q0F u.1 = 0 → q0F v.1 = 0 → q0F (u.1 + v.1) = 0) := by
    intro L hnd hmem hchk
    have hcardR : Fintype.card R = L.length := by
      rw [← List.toFinset_card_of_nodup hnd]
      refine Finset.card_bij (fun v _ => e16 v.1) ?_ ?_ ?_
      · intro v _
        rw [List.mem_toFinset, hmem, e16.symm_apply_apply]
        exact v.2
      · intro v1 _ v2 _ hEq
        exact Subtype.ext (e16.injective hEq)
      · intro x hx
        rw [List.mem_toFinset, hmem] at hx
        exact ⟨⟨e16.symm x, hx⟩, Finset.mem_univ _, e16.apply_symm_apply x⟩
    let ZL := L.filter (fun x => !q0b x)
    have hZnd : ZL.Nodup := hnd.filter _
    have hcardZ : (Finset.univ.filter (fun v : R => q0F v.1 = 0)).card = ZL.length := by
      rw [← List.toFinset_card_of_nodup hZnd]
      refine Finset.card_bij (fun v _ => e16 v.1) ?_ ?_ ?_
      · intro v hv
        have hq0 : q0F v.1 = 0 := (Finset.mem_filter.mp hv).2
        rw [List.mem_toFinset, List.mem_filter]
        refine ⟨(hmem _).mpr (by rw [e16.symm_apply_apply]; exact v.2), ?_⟩
        simp [(q0F_iff_q0b v.1).mp hq0]
      · intro v1 _ v2 _ hEq
        exact Subtype.ext (e16.injective hEq)
      · intro x hx
        rw [List.mem_toFinset, List.mem_filter] at hx
        have hxR : e16.symm x ∈ R := (hmem x).mp hx.1
        have hqb : q0b x = false := by simpa using hx.2
        refine ⟨⟨e16.symm x, hxR⟩, ?_, e16.apply_symm_apply x⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (q0F_iff_q0b _).mpr (by rw [e16.apply_symm_apply]; exact hqb)⟩
    unfold checkSubList at hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true'] at hchk
    rw [hcardR, hcardZ]
    rcases hchk with hge | ⟨heq4, hclosed⟩
    · exact Or.inl hge
    · refine Or.inr ⟨heq4, fun u v hu hv => ?_⟩
      have huZ : e16 u.1 ∈ ZL := List.mem_filter.mpr
        ⟨(hmem _).mpr (by rw [e16.symm_apply_apply]; exact u.2), by simp [(q0F_iff_q0b u.1).mp hu]⟩
      have hvZ : e16 v.1 ∈ ZL := List.mem_filter.mpr
        ⟨(hmem _).mpr (by rw [e16.symm_apply_apply]; exact v.2), by simp [(q0F_iff_q0b v.1).mp hv]⟩
      have hcl := hclosed (e16 u.1) huZ (e16 v.1) hvZ
      rw [q0F_iff_q0b, e16_add]
      exact hcl
  have hcases : Module.finrank F R = 0 ∨ Module.finrank F R = 1 ∨ Module.finrank F R = 2 ∨
      Module.finrank F R = 3 ∨ Module.finrank F R = 4 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · have hbot : R = ⊥ := Submodule.finrank_eq_zero.mp h0
    left
    have hcardR : Fintype.card R = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨0, fun ⟨x, hx⟩ => Subtype.ext (by rw [hbot] at hx; exact hx)⟩
    have h0mem : (0 : R) ∈ Finset.univ.filter (fun v : R => q0F v.1 = 0) := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simp [q0F]⟩
    have hpos : 1 ≤ (Finset.univ.filter (fun v : R => q0F v.1 = 0)).card :=
      Finset.card_pos.mpr ⟨0, h0mem⟩
    omega
  · let bR := Module.finBasisOfFinrankEq F R h1
    let u : Fin 16 := e16 (bR 0).1
    have hu_ne : u ≠ 0 := by
      intro h0
      have hb0 : (bR 0).1 = 0 := e16.injective (by rw [e16_zero]; exact h0)
      exact bR.ne_zero 0 (Subtype.ext hb0)
    have hnd : ([0, u] : List (Fin 16)).Nodup := by simp [hu_ne.symm]
    refine hfromList [0, u] hnd ?_ (checkSub1 u hu_ne)
    intro x
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · rw [← e16_zero, e16.symm_apply_apply]; exact R.zero_mem
      · rw [e16.symm_apply_apply]; exact (bR 0).2
    · intro hx
      let rx : R := ⟨e16.symm x, hx⟩
      have hrep := (bR.sum_repr rx).symm
      rw [Fin.sum_univ_one] at hrep
      rcases zmod2_cases (bR.repr rx 0) with hc | hc
      · left
        have : rx = 0 := by rw [hrep, hc, zero_smul]
        have : e16.symm x = 0 := congrArg Subtype.val this
        rw [← e16.apply_symm_apply x, this, e16_zero]
      · right
        have : rx = bR 0 := by rw [hrep, hc, one_smul]
        have : e16.symm x = (bR 0).1 := congrArg Subtype.val this
        rw [← e16.apply_symm_apply x, this]
  · let bR := Module.finBasisOfFinrankEq F R h2
    let u : Fin 16 := e16 (bR 0).1
    let v : Fin 16 := e16 (bR 1).1
    have hu_ne : u ≠ 0 := fun h => bR.ne_zero 0 (Subtype.ext (e16.injective (by rw [Submodule.coe_zero, e16_zero]; exact h)))
    have hv_ne : v ≠ 0 := fun h => bR.ne_zero 1 (Subtype.ext (e16.injective (by rw [Submodule.coe_zero, e16_zero]; exact h)))
    have huv_ne : u ≠ v := fun h => by
      have : bR 0 = bR 1 := Subtype.ext (e16.injective h)
      exact absurd (bR.injective this) (by decide)
    have huxv_0 : xor16 u v ≠ 0 := by
      rw [← e16_add]; intro h
      have hadd : (bR 0).1 + (bR 1).1 = 0 := e16.injective (by rw [e16_zero]; exact h)
      have haddR : bR 0 + bR 1 = 0 := Subtype.ext hadd
      have hlin : (1 : F) • bR 0 + (1 : F) • bR 1 = 0 := by simpa using haddR
      have h0 := bR.linearIndependent
      rw [Fintype.linearIndependent_iff] at h0
      have := h0 (fun _ => 1) (by rw [Fin.sum_univ_two]; exact hlin) 0
      exact absurd this (by decide)
    have huxv_u : xor16 u v ≠ u := by
      rw [← e16_add]; intro h
      have : (bR 0).1 + (bR 1).1 = (bR 0).1 := e16.injective h
      have h10 : (bR 1).1 = 0 := by simpa using this
      exact hv_ne (by dsimp only [v]; rw [h10, e16_zero])
    have huxv_v : xor16 u v ≠ v := by
      rw [← e16_add]; intro h
      have : (bR 0).1 + (bR 1).1 = (bR 1).1 := e16.injective h
      have h00 : (bR 0).1 = 0 := by simpa using this
      exact hu_ne (by dsimp only [u]; rw [h00, e16_zero])
    have hnd : ([0, u, v, xor16 u v] : List (Fin 16)).Nodup := by
      simp [hu_ne.symm, hv_ne.symm, huv_ne, huxv_0.symm, huxv_u.symm, huxv_v.symm]
    refine hfromList [0, u, v, xor16 u v] hnd ?_ (checkSub2 u v hu_ne hv_ne huv_ne)
    intro x
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · rw [← e16_zero, e16.symm_apply_apply]; exact R.zero_mem
      · rw [e16.symm_apply_apply]; exact (bR 0).2
      · rw [e16.symm_apply_apply]; exact (bR 1).2
      · rw [← e16_add, e16.symm_apply_apply]; exact R.add_mem (bR 0).2 (bR 1).2
    · intro hx
      let rx : R := ⟨e16.symm x, hx⟩
      have hrep := (bR.sum_repr rx).symm
      rw [Fin.sum_univ_two] at hrep
      rcases zmod2_cases (bR.repr rx 0) with c0 | c0 <;> rcases zmod2_cases (bR.repr rx 1) with c1 | c1
      · left
        have hrx : rx = 0 := by rw [hrep, c0, c1]; simp
        have : e16.symm x = 0 := congrArg Subtype.val hrx
        rw [← e16.apply_symm_apply x, this, e16_zero]
      · right; right; left
        have hrx : rx = bR 1 := by rw [hrep, c0, c1]; simp
        have : e16.symm x = (bR 1).1 := congrArg Subtype.val hrx
        rw [← e16.apply_symm_apply x, this]
      · right; left
        have hrx : rx = bR 0 := by rw [hrep, c0, c1]; simp
        have : e16.symm x = (bR 0).1 := congrArg Subtype.val hrx
        rw [← e16.apply_symm_apply x, this]
      · right; right; right
        have hrx : rx = bR 0 + bR 1 := by rw [hrep, c0, c1]; simp
        have : e16.symm x = (bR 0).1 + (bR 1).1 := congrArg Subtype.val hrx
        rw [← e16.apply_symm_apply x, this, e16_add]
  · rcases Submodule.exists_isCompl R with ⟨R', hcomp⟩
    have hR'dim : Module.finrank F R' = 1 := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hcomp
      have h4' : Module.finrank F (Fin 4 → F) = 4 := by simp
      omega
    let bR' := Module.finBasisOfFinrankEq F R' hR'dim
    let eP := Submodule.prodEquivOfIsCompl R R' hcomp
    let L : (Fin 4 → F) →ₗ[F] F :=
      (LinearMap.proj (0 : Fin 1)).comp (bR'.equivFun.toLinearMap.comp ((LinearMap.snd F R R').comp eP.symm.toLinearMap))
    have hker : ∀ v : Fin 4 → F, v ∈ R ↔ L v = 0 := by
      intro v
      constructor
      · intro hv
        have hsym : eP.symm v = (⟨v, hv⟩, 0) := by
          apply eP.injective; rw [eP.apply_symm_apply]; change v = v + 0; simp
        simp [L, hsym]
      · intro hLv
        have hfun : bR'.equivFun (eP.symm v).2 = 0 := by
          funext i; fin_cases i; exact hLv
        have hsnd : (eP.symm v).2 = 0 := bR'.equivFun.injective (by simpa using hfun)
        have hv' : v = ((eP.symm v).1 : Fin 4 → F) := by
          calc v = eP (eP.symm v) := (eP.apply_symm_apply v).symm
            _ = ((eP.symm v).1 : Fin 4 → F) + ((eP.symm v).2 : Fin 4 → F) := rfl
            _ = ((eP.symm v).1 : Fin 4 → F) := by rw [hsnd]; simp
        rw [hv']; exact (eP.symm v).1.2
    let w : Fin 16 := e16 (fun i => L (Pi.single i 1))
    have hLw : ∀ x : Fin 16, L (e16.symm x) = 0 ↔ dot16 w x = false := by
      intro x
      have hx_exp : e16.symm x = ∑ i : Fin 4, (e16.symm x i) • Pi.single i (1 : F) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hx_exp, map_sum]
      simp only [map_smul, smul_eq_mul]
      have hdot : ∀ (a b : Fin 16),
          (∑ i : Fin 4, (e16.symm b i) * (e16.symm a i) = 0) ↔ dot16 a b = false := by
        intro a b; fin_cases a <;> fin_cases b <;> decide
      have hwa : ∀ i : Fin 4, L (Pi.single i 1) = e16.symm w i := by
        intro i; dsimp only [w]; rw [e16.symm_apply_apply]
      simp_rw [hwa]
      exact hdot w x
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hL0 : L = 0 := by
        apply LinearMap.ext; intro v
        have hv : v = e16.symm (e16 v) := (e16.symm_apply_apply v).symm
        rw [LinearMap.zero_apply]
        conv_lhs => rw [hv]
        rw [hLw, hw0]
        generalize e16 v = x; fin_cases x <;> decide
      have htop : R = ⊤ := by ext v; simp [hker, hL0]
      have hfin : Module.finrank F R = 4 := by rw [htop]; simp
      omega
    have hnd : ((List.finRange 16).filter (fun x => !dot16 w x)).Nodup :=
      (List.nodup_finRange 16).filter _
    refine hfromList ((List.finRange 16).filter (fun x => !dot16 w x)) hnd ?_ (checkSub3 w hw_ne)
    intro x
    simp [List.mem_filter, List.mem_finRange, hker, hLw]
  · have htop : R = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h4]; simp)
    refine hfromList (List.finRange 16) (List.nodup_finRange 16) ?_ checkSub4
    intro x; simp [htop]

private def cAB (ma mb mc md : Fin 16) : Bool :=
  xor (xor (bt16 ma 0 && bt16 md 1) (bt16 ma 1 && bt16 md 0))
      (xor (bt16 mb 0 && bt16 mc 1) (bt16 mb 1 && bt16 mc 0))
private def cAC (ma mb mc md : Fin 16) : Bool :=
  xor (xor (bt16 ma 0 && bt16 md 2) (bt16 ma 2 && bt16 md 0))
      (xor (bt16 mb 0 && bt16 mc 2) (bt16 mb 2 && bt16 mc 0))
private def cBD (ma mb mc md : Fin 16) : Bool :=
  xor (xor (bt16 ma 1 && bt16 md 3) (bt16 ma 3 && bt16 md 1))
      (xor (bt16 mb 1 && bt16 mc 3) (bt16 mb 3 && bt16 mc 1))
private def cCD (ma mb mc md : Fin 16) : Bool :=
  xor (xor (bt16 ma 2 && bt16 md 3) (bt16 ma 3 && bt16 md 2))
      (xor (bt16 mb 2 && bt16 mc 3) (bt16 mb 3 && bt16 mc 2))
private def cBC (ma mb mc md : Fin 16) : Bool :=
  xor (xor (xor (bt16 ma 0 && bt16 md 3) (bt16 ma 3 && bt16 md 0))
           (xor (bt16 ma 1 && bt16 md 2) (bt16 ma 2 && bt16 md 1)))
      (xor (xor (bt16 mb 0 && bt16 mc 3) (bt16 mb 3 && bt16 mc 0))
           (xor (bt16 mb 1 && bt16 mc 2) (bt16 mb 2 && bt16 mc 1)))

private def crossZero (ma mb mc md : Fin 16) : Bool :=
  !cAB ma mb mc md && !cAC ma mb mc md && !cBD ma mb mc md && !cCD ma mb mc md && !cBC ma mb mc md

private def sqBit (ma mb mc md : Fin 16) (i : ℕ) : Bool :=
  xor (bt16 ma i && bt16 md i) (bt16 mb i && bt16 mc i)

private def list12 : List (Fin 16 × Fin 16 × Fin 16 × Fin 16) :=
  [(1, 2, 4, 8), (1, 4, 2, 8), (3, 2, 15, 10), (3, 15, 2, 10),
   (5, 4, 15, 12), (5, 15, 4, 12), (8, 2, 4, 1), (8, 4, 2, 1),
   (10, 2, 15, 3), (10, 15, 2, 3), (12, 4, 15, 5), (12, 15, 4, 5)]

private def sf16 (ma md : Fin 16) : List (Fin 16) :=
  (List.finRange 16).filter (fun x =>
    xor (xor (q0b x) (dot16 ma x)) (xor (dot16 md x) (dot16 ma x && dot16 md x)))

private def cand16 (ma md : Fin 16) : List (Fin 16) :=
  (List.finRange 16).filter (fun m => (sf16 ma md).all (fun x => dot16 m x))

private lemma bc_sf_len4 : ∀ mb mc : Fin 16, mb ≠ 0 → mc ≠ 0 → mb ≠ mc →
    ((List.finRange 16).filter (fun x => dot16 mb x && dot16 mc x)).length = 4 := by decide

private lemma sym12_decide :
    ∀ ma md : Fin 16, (sf16 ma md).length = 4 →
      ∀ mb ∈ cand16 ma md, ∀ mc ∈ cand16 ma md,
        (List.finRange 16).all (fun x => q4b ma mb mc md x == q0b x) = true →
        crossZero ma mb mc md = true ∧
        (sqBit ma mb mc md 0 = false → sqBit ma mb mc md 1 = false →
         sqBit ma mb mc md 2 = false → sqBit ma mb mc md 3 = false →
         (ma, mb, mc, md) ∈ list12) := by decide

private def bK {K : Type} [Field K] (b : Bool) : K := if b then 1 else 0

private lemma bK_and {K : Type} [Field K] (a b : Bool) : bK (K := K) (a && b) = bK a * bK b := by
  cases a <;> cases b <;> simp [bK]

private lemma bK_xor {K : Type} [Field K] [Algebra F K] (a b : Bool) :
    bK (K := K) (xor a b) = bK a + bK b := by
  cases a <;> cases b <;> simp [bK, char2_add_self]

private def evalMask {K : Type} [Field K] (A B C D : K) (m : Fin 16) : K :=
  bK (bt16 m 0) * A + bK (bt16 m 1) * B + bK (bt16 m 2) * C + bK (bt16 m 3) * D

private lemma evalMask_prod_eq_sq {K : Type} [Field K] [Algebra F K]
    (A B C D : K) (hAD : A * D = B * C) (ma mb mc md : Fin 16)
    (hcross : crossZero ma mb mc md = true) :
    evalMask A B C D ma * evalMask A B C D md + evalMask A B C D mb * evalMask A B C D mc =
      (bK (sqBit ma mb mc md 0) * A + bK (sqBit ma mb mc md 1) * B +
       bK (sqBit ma mb mc md 2) * C + bK (sqBit ma mb mc md 3) * D) *
      (bK (sqBit ma mb mc md 0) * A + bK (sqBit ma mb mc md 1) * B +
       bK (sqBit ma mb mc md 2) * C + bK (sqBit ma mb mc md 3) * D) := by
  unfold crossZero at hcross
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcross
  rcases hcross with ⟨⟨⟨⟨hAB, hAC⟩, hBD⟩, hCD⟩, hBC⟩
  have h2 : (2 : K) = 0 := char2_two_eq_zero
  have hsq : ∀ b : Bool, bK (K := K) b * bK b = bK b := by
    intro b; cases b <;> simp [bK]
  have hzero : ∀ b : Bool, b = false → bK (K := K) b = 0 := by
    intro b hb; rw [hb]; rfl
  have eAB : bK (K := K) (bt16 ma 0) * bK (bt16 md 1) + bK (bt16 ma 1) * bK (bt16 md 0) +
             bK (bt16 mb 0) * bK (bt16 mc 1) + bK (bt16 mb 1) * bK (bt16 mc 0) = 0 := by
    have := hzero _ hAB; unfold cAB at this
    simpa [bK_xor, bK_and, add_assoc] using this
  have eAC : bK (K := K) (bt16 ma 0) * bK (bt16 md 2) + bK (bt16 ma 2) * bK (bt16 md 0) +
             bK (bt16 mb 0) * bK (bt16 mc 2) + bK (bt16 mb 2) * bK (bt16 mc 0) = 0 := by
    have := hzero _ hAC; unfold cAC at this
    simpa [bK_xor, bK_and, add_assoc] using this
  have eBD : bK (K := K) (bt16 ma 1) * bK (bt16 md 3) + bK (bt16 ma 3) * bK (bt16 md 1) +
             bK (bt16 mb 1) * bK (bt16 mc 3) + bK (bt16 mb 3) * bK (bt16 mc 1) = 0 := by
    have := hzero _ hBD; unfold cBD at this
    simpa [bK_xor, bK_and, add_assoc] using this
  have eCD : bK (K := K) (bt16 ma 2) * bK (bt16 md 3) + bK (bt16 ma 3) * bK (bt16 md 2) +
             bK (bt16 mb 2) * bK (bt16 mc 3) + bK (bt16 mb 3) * bK (bt16 mc 2) = 0 := by
    have := hzero _ hCD; unfold cCD at this
    simpa [bK_xor, bK_and, add_assoc] using this
  have eBC : bK (K := K) (bt16 ma 0) * bK (bt16 md 3) + bK (bt16 ma 3) * bK (bt16 md 0) +
             bK (bt16 ma 1) * bK (bt16 md 2) + bK (bt16 ma 2) * bK (bt16 md 1) +
             bK (bt16 mb 0) * bK (bt16 mc 3) + bK (bt16 mb 3) * bK (bt16 mc 0) +
             bK (bt16 mb 1) * bK (bt16 mc 2) + bK (bt16 mb 2) * bK (bt16 mc 1) = 0 := by
    have := hzero _ hBC; unfold cBC at this
    simpa [bK_xor, bK_and, add_assoc] using this
  have hs0 : bK (K := K) (sqBit ma mb mc md 0) =
      bK (bt16 ma 0) * bK (bt16 md 0) + bK (bt16 mb 0) * bK (bt16 mc 0) := by
    simp [sqBit, bK_xor, bK_and]
  have hs1 : bK (K := K) (sqBit ma mb mc md 1) =
      bK (bt16 ma 1) * bK (bt16 md 1) + bK (bt16 mb 1) * bK (bt16 mc 1) := by
    simp [sqBit, bK_xor, bK_and]
  have hs2 : bK (K := K) (sqBit ma mb mc md 2) =
      bK (bt16 ma 2) * bK (bt16 md 2) + bK (bt16 mb 2) * bK (bt16 mc 2) := by
    simp [sqBit, bK_xor, bK_and]
  have hs3 : bK (K := K) (sqBit ma mb mc md 3) =
      bK (bt16 ma 3) * bK (bt16 md 3) + bK (bt16 mb 3) * bK (bt16 mc 3) := by
    simp [sqBit, bK_xor, bK_and]
  have hrhs :
      (bK (sqBit ma mb mc md 0) * A + bK (sqBit ma mb mc md 1) * B +
       bK (sqBit ma mb mc md 2) * C + bK (sqBit ma mb mc md 3) * D) *
      (bK (sqBit ma mb mc md 0) * A + bK (sqBit ma mb mc md 1) * B +
       bK (sqBit ma mb mc md 2) * C + bK (sqBit ma mb mc md 3) * D) =
      bK (sqBit ma mb mc md 0) * (A * A) + bK (sqBit ma mb mc md 1) * (B * B) +
      bK (sqBit ma mb mc md 2) * (C * C) + bK (sqBit ma mb mc md 3) * (D * D) := by
    set s0 : K := bK (sqBit ma mb mc md 0)
    set s1 : K := bK (sqBit ma mb mc md 1)
    set s2 : K := bK (sqBit ma mb mc md 2)
    set s3 : K := bK (sqBit ma mb mc md 3)
    have hq0 : s0 * s0 = s0 := hsq _
    have hq1 : s1 * s1 = s1 := hsq _
    have hq2 : s2 * s2 = s2 := hsq _
    have hq3 : s3 * s3 = s3 := hsq _
    calc (s0 * A + s1 * B + s2 * C + s3 * D) * (s0 * A + s1 * B + s2 * C + s3 * D)
        = (s0 * s0) * (A * A) + (s1 * s1) * (B * B) + (s2 * s2) * (C * C) + (s3 * s3) * (D * D) +
          (2 : K) * (s0 * s1 * A * B + s0 * s2 * A * C + s0 * s3 * A * D +
                     s1 * s2 * B * C + s1 * s3 * B * D + s2 * s3 * C * D) := by ring
      _ = s0 * (A * A) + s1 * (B * B) + s2 * (C * C) + s3 * (D * D) := by
          rw [hq0, hq1, hq2, hq3, h2]; ring
  rw [hrhs, hs0, hs1, hs2, hs3]
  unfold evalMask
  linear_combination
    (A * B) * eAB + (A * C) * eAC + (B * D) * eBD + (C * D) * eCD + (B * C) * eBC +
    (bK (bt16 ma 0) * bK (bt16 md 3) + bK (bt16 ma 3) * bK (bt16 md 0) +
     bK (bt16 mb 0) * bK (bt16 mc 3) + bK (bt16 mb 3) * bK (bt16 mc 0)) * hAD

private lemma hamming_ball_packing {α : Type*} [DecidableEq α]
    (U : Finset α) (M : Finset (Finset α)) (e : ℕ)
    (hsep : ∀ S ∈ M, ∀ T ∈ M, S ≠ T → e + 1 ≤ (U ∩ (S \ T)).card) :
    M.card * (∑ j ∈ Finset.range (e + 1), Nat.choose U.card j) ≤ 2 ^ U.card := by
  let trace : Finset α → Finset α := fun S => U ∩ S
  let ball : Finset α → Finset (Finset α) := fun S =>
    U.powerset.filter (fun A => (symmDiff A (trace S)).card ≤ e)
  have hball_card : ∀ S ∈ M, (ball S).card = ∑ j ∈ Finset.range (e + 1), Nat.choose U.card j := by
    intro S _
    have hbij : (ball S).card = (U.powerset.filter (fun D => D.card ≤ e)).card := by
      refine Finset.card_bij (fun A _ => symmDiff A (trace S)) ?_ ?_ ?_
      · intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAU, hcard⟩
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, hcard⟩
        intro x hx
        rw [Finset.mem_symmDiff] at hx
        rcases hx with ⟨hxA, _⟩ | ⟨hxT, _⟩
        · exact Finset.mem_powerset.mp hAU hxA
        · exact (Finset.mem_inter.mp hxT).1
      · intro A1 _ A2 _ hEq
        have h1 : symmDiff (symmDiff A1 (trace S)) (trace S) = A1 := by simp
        have h2 : symmDiff (symmDiff A2 (trace S)) (trace S) = A2 := by simp
        rw [← h1, ← h2, hEq]
      · intro D hD
        rcases Finset.mem_filter.mp hD with ⟨hDU, hcard⟩
        refine ⟨symmDiff D (trace S), ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨?_, ?_⟩
          · intro x hx
            rw [Finset.mem_symmDiff] at hx
            rcases hx with ⟨hxD, _⟩ | ⟨hxT, _⟩
            · exact Finset.mem_powerset.mp hDU hxD
            · exact (Finset.mem_inter.mp hxT).1
          · have : symmDiff (symmDiff D (trace S)) (trace S) = D := by simp
            rw [this]; exact hcard
        · simp
    rw [hbij]
    have hbiU : U.powerset.filter (fun D => D.card ≤ e) =
        (Finset.range (e + 1)).biUnion (fun j => U.powersetCard j) := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hDU, hc⟩; exact ⟨D.card, by omega, hDU, rfl⟩
      · rintro ⟨j, hj, hDU, rfl⟩; exact ⟨hDU, by omega⟩
    rw [hbiU, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun j _ => Finset.card_powersetCard j U)
    · intro j1 _ j2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro D h1 h2
      exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  have hdisj : Set.PairwiseDisjoint (↑M : Set (Finset α)) ball := by
    intro S hS T hT hne
    rw [Function.onFun, Finset.disjoint_left]
    intro A hAS hAT
    have hcS : (symmDiff A (trace S)).card ≤ e := (Finset.mem_filter.mp hAS).2
    have hcT : (symmDiff A (trace T)).card ≤ e := (Finset.mem_filter.mp hAT).2
    have htri : symmDiff (trace S) (trace T) ⊆ symmDiff A (trace S) ∪ symmDiff A (trace T) := by
      intro x hx
      simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢
      by_cases hxA : x ∈ A <;> tauto
    have hle2e : (symmDiff (trace S) (trace T)).card ≤ 2 * e := by
      calc (symmDiff (trace S) (trace T)).card
          ≤ (symmDiff A (trace S) ∪ symmDiff A (trace T)).card := Finset.card_le_card htri
        _ ≤ (symmDiff A (trace S)).card + (symmDiff A (trace T)).card := Finset.card_union_le _ _
        _ ≤ e + e := Nat.add_le_add hcS hcT
        _ = 2 * e := by omega
    have hST_eq : trace S \ trace T = U ∩ (S \ T) := by
      ext x; simp [trace, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hTS_eq : trace T \ trace S = U ∩ (T \ S) := by
      ext x; simp [trace, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hge1 : e + 1 ≤ (trace S \ trace T).card := by rw [hST_eq]; exact hsep S hS T hT hne
    have hge2 : e + 1 ≤ (trace T \ trace S).card := by rw [hTS_eq]; exact hsep T hT S hS hne.symm
    have hsd : (symmDiff (trace S) (trace T)).card =
        (trace S \ trace T).card + (trace T \ trace S).card :=
      Finset.card_union_of_disjoint
        (Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1))
    omega
  have hsub : M.biUnion ball ⊆ U.powerset := by
    intro A hA
    rcases Finset.mem_biUnion.mp hA with ⟨S, _, hAS⟩
    exact (Finset.mem_filter.mp hAS).1
  calc M.card * (∑ j ∈ Finset.range (e + 1), Nat.choose U.card j)
      = ∑ S ∈ M, (ball S).card := by
        rw [Finset.sum_congr rfl hball_card, Finset.sum_const, smul_eq_mul]
    _ = (M.biUnion ball).card := (Finset.card_biUnion hdisj).symm
    _ ≤ U.powerset.card := Finset.card_le_card hsub
    _ = 2 ^ U.card := Finset.card_powerset U

private lemma surj_of_linIndep_forms {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    {m : ℕ} (fs : Fin m → (K →ₗ[F] F)) (hind : LinearIndependent F fs) :
    Function.Surjective (fun x : K => fun i : Fin m => fs i x) := by
  let Ψ : K →ₗ[F] (Fin m → F) := LinearMap.pi fs
  change Function.Surjective Ψ
  rw [← LinearMap.range_eq_top]
  by_contra hne
  rcases Submodule.exists_isCompl (LinearMap.range Ψ) with ⟨R', hcomp⟩
  have hR'_ne : R' ≠ ⊥ := by
    intro hbot
    apply hne
    have hsup := hcomp.sup_eq_top
    rw [hbot, sup_bot_eq] at hsup
    exact hsup
  have hdim_pos : 0 < Module.finrank F R' := by
    by_contra h0
    exact hR'_ne (Submodule.finrank_eq_zero.mp (by omega))
  let bR' := Module.finBasis F R'
  let eP := Submodule.prodEquivOfIsCompl (LinearMap.range Ψ) R' hcomp
  let φ : (Fin m → F) →ₗ[F] F :=
    (LinearMap.proj (⟨0, hdim_pos⟩ : Fin (Module.finrank F R'))).comp
      (bR'.equivFun.toLinearMap.comp ((LinearMap.snd F _ _).comp eP.symm.toLinearMap))
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hv := LinearMap.congr_fun h0 ((bR' ⟨0, hdim_pos⟩ : R') : Fin m → F)
    have hsym : eP.symm ((bR' ⟨0, hdim_pos⟩ : R') : Fin m → F) = (0, bR' ⟨0, hdim_pos⟩) := by
      apply eP.injective; rw [eP.apply_symm_apply]
      change ((bR' ⟨0, hdim_pos⟩ : R') : Fin m → F) = 0 + ((bR' ⟨0, hdim_pos⟩ : R') : Fin m → F)
      simp
    simp [φ, hsym] at hv
  have hφ_range : ∀ x : K, φ (Ψ x) = 0 := by
    intro x
    have hsym : eP.symm (Ψ x) = (⟨Ψ x, ⟨x, rfl⟩⟩, 0) := by
      apply eP.injective; rw [eP.apply_symm_apply]
      change Ψ x = Ψ x + 0; simp
    simp [φ, hsym]
  let c : Fin m → F := fun i => φ (Pi.single i 1)
  have hsum_zero : ∑ i : Fin m, c i • fs i = 0 := by
    ext x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    have hΨx : Ψ x = ∑ i : Fin m, (fs i x) • Pi.single i (1 : F) := by
      ext j; simp [Ψ, Finset.sum_apply, Pi.single_apply]
    have h0 := hφ_range x
    rw [hΨx, map_sum] at h0
    simp only [map_smul, smul_eq_mul] at h0
    simpa [c, mul_comm] using h0
  rw [Fintype.linearIndependent_iff] at hind
  have hc0 : ∀ i : Fin m, c i = 0 := hind c hsum_zero
  apply hφ_ne
  apply LinearMap.ext; intro v
  have hv : v = ∑ i : Fin m, (v i) • Pi.single i (1 : F) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul, LinearMap.zero_apply]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have : φ (Pi.single i 1) = 0 := hc0 i
  rw [this, mul_zero]

private lemma card_fiber_of_surj {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Fintype K] [DecidableEq K]
    {m : ℕ} (Ψ : K →ₗ[F] (Fin m → F)) (hsurj : Function.Surjective Ψ)
    (v : Fin m → F) :
    2 ^ m * (Finset.univ.filter (fun x : K => Ψ x = v)).card = 2 ^ Module.finrank F K := by
  classical
  rcases hsurj v with ⟨x0, hx0⟩
  have hshift : (Finset.univ.filter (fun x : K => Ψ x = v)).card =
      Fintype.card (LinearMap.ker Ψ) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun x hx => ⟨x - x0, by
      rw [LinearMap.mem_ker, map_sub, (Finset.mem_filter.mp hx).2, hx0, sub_self]⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x1 _ x2 _ hEq
      have hsub : x1 - x0 = x2 - x0 := congrArg Subtype.val hEq
      exact sub_left_inj.mp hsub
    · intro ⟨y, hy⟩ _
      refine ⟨x0 + y, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [map_add, hx0, LinearMap.mem_ker.mp hy, add_zero]⟩
      · apply Subtype.ext; simp
  rw [hshift]
  rcases Submodule.exists_isCompl (LinearMap.ker Ψ) with ⟨W', hcomp⟩
  have hrange : LinearMap.range Ψ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [hrange, finrank_top] at hrk
  have hm_eq : Module.finrank F (Fin m → F) = m := by simp
  rw [hm_eq] at hrk
  have hcard_ker : Fintype.card (LinearMap.ker Ψ) = 2 ^ Module.finrank F (LinearMap.ker Ψ) := by
    let b := Module.finBasis F (LinearMap.ker Ψ)
    rw [Fintype.card_congr b.equivFun.toEquiv]; simp [F]
  rw [hcard_ker, ← pow_add, hrk]

private lemma card_preimage_eq_mul_ker {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Fintype K] [DecidableEq K]
    {m : ℕ} (Ψ : K →ₗ[F] (Fin m → F)) (p : (Fin m → F) → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun x : K => p (Ψ x))).card * Fintype.card (LinearMap.range Ψ) =
      (Finset.univ.filter (fun v : LinearMap.range Ψ => p v.1)).card * Fintype.card K := by
  classical
  have hker_card : ∀ v : LinearMap.range Ψ,
      (Finset.univ.filter (fun x : K => Ψ x = v.1)).card = Fintype.card (LinearMap.ker Ψ) := by
    intro ⟨v, x0, hx0⟩
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun x hx => ⟨x - x0, by
      rw [LinearMap.mem_ker, map_sub, (Finset.mem_filter.mp hx).2, hx0, sub_self]⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x1 _ x2 _ hEq
      exact sub_left_inj.mp (congrArg Subtype.val hEq)
    · intro ⟨y, hy⟩ _
      refine ⟨x0 + y, ?_, Subtype.ext (by simp)⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [map_add, hx0, LinearMap.mem_ker.mp hy, add_zero]⟩
  have hpart : ∀ q : (Fin m → F) → Prop, [DecidablePred q] →
      (Finset.univ.filter (fun x : K => q (Ψ x))).card =
        (Finset.univ.filter (fun v : LinearMap.range Ψ => q v.1)).card *
          Fintype.card (LinearMap.ker Ψ) := by
    intro q _
    have hbiU : Finset.univ.filter (fun x : K => q (Ψ x)) =
        (Finset.univ.filter (fun v : LinearMap.range Ψ => q v.1)).biUnion
          (fun v => Finset.univ.filter (fun x : K => Ψ x = v.1)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hq; exact ⟨⟨Ψ x, ⟨x, rfl⟩⟩, hq, rfl⟩
      · rintro ⟨v, hqv, hEq⟩; rw [hEq]; exact hqv
    rw [hbiU, Finset.card_biUnion]
    · simp_rw [hker_card]
      rw [Finset.sum_const, smul_eq_mul]
    · intro v1 _ v2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      exact hne (Subtype.ext (h1.symm.trans h2))
  have h1 := hpart p
  have h2 := hpart (fun _ => True)
  simp only [Finset.filter_true, Finset.card_univ] at h2
  rw [h1, h2]
  ring

private lemma linIndep_four_of_avoid {K : Type} [Field K] [Algebra F K]
    (A B C : K) (hA : A ≠ 0) (hB0 : B ≠ 0) (hBA : B ≠ A)
    (hC0 : C ≠ 0) (hCA : C ≠ A) (hCB : C ≠ B) (hCAB : C ≠ A + B)
    (hC5 : C ≠ A * A / B) (hC6 : C ≠ A * A / B + A)
    (hC7 : C ≠ A * A / (A + B)) (hC8 : C ≠ A * B / (A + B)) :
    LinearIndependent F ![A, B, C, B * C / A] := by
  have hAB_ne : A + B ≠ 0 := by
    intro h
    apply hBA
    calc B = (A + B) + A := by rw [add_comm A B, add_assoc, char2_add_self, add_zero]
      _ = A := by rw [h, zero_add]
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  rw [Fin.sum_univ_four] at hsum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsum
  have hsmul : ∀ (a : F) (x : K), a • x = (if a = 1 then x else 0) := by
    intro a x; rcases zmod2_cases a with rfl | rfl <;> simp
  have hsum' : (if c 0 = 1 then A else 0) + (if c 1 = 1 then B else 0) +
      (if c 2 = 1 then C else 0) + (if c 3 = 1 then B * C / A else 0) = 0 := by
    simpa [hsmul] using hsum
  have hadd_eq : ∀ x y : K, x + y = 0 → x = y := by
    intro x y h
    calc x = (x + y) + y := by rw [add_assoc, char2_add_self, add_zero]
      _ = y := by rw [h, zero_add]
  rcases zmod2_cases (c 0) with h0 | h0 <;> rcases zmod2_cases (c 1) with h1 | h1 <;>
  rcases zmod2_cases (c 2) with h2 | h2 <;> rcases zmod2_cases (c 3) with h3 | h3
  · intro i; fin_cases i <;> assumption
  · simp [h0, h1, h2, h3] at hsum'
    rcases hsum' with (rfl | rfl) | rfl
    · exact (hB0 rfl).elim
    · exact (hC0 rfl).elim
    · exact (hA rfl).elim
  · simp [h0, h1, h2, h3] at hsum'; exact (hC0 hsum').elim
  · simp [h0, h1, h2, h3] at hsum'
    have hEq := hadd_eq _ _ hsum'
    have hmul : C * A = B * C := by
      have := congrArg (· * A) hEq
      rwa [div_mul_cancel₀ _ hA] at this
    have : A = B := mul_right_cancel₀ hC0 (by rw [mul_comm, hmul, mul_comm])
    exact (hBA this.symm).elim
  · simp [h0, h1, h2, h3] at hsum'; exact (hB0 hsum').elim
  · simp [h0, h1, h2, h3] at hsum'
    have hEq := hadd_eq _ _ hsum'
    have hmul : B * A = B * C := by
      have := congrArg (· * A) hEq
      rwa [div_mul_cancel₀ _ hA] at this
    exact (hCA (mul_left_cancel₀ hB0 hmul).symm).elim
  · simp [h0, h1, h2, h3] at hsum'; exact (hCB (hadd_eq _ _ hsum').symm).elim
  · simp [h0, h1, h2, h3] at hsum'
    have hmul : (A + B) * C = A * B := by
      have h1' : (B + C) * A = B * C := by
        have := congrArg (· * A) (hadd_eq _ _ hsum')
        rwa [div_mul_cancel₀ _ hA] at this
      have h2' : (A + B) * C + A * B = (B + C) * A + B * C := by ring
      rw [h1', char2_add_self] at h2'
      exact hadd_eq _ _ h2'
    exact (hC8 (eq_div_of_mul_eq hAB_ne (by rw [mul_comm]; exact hmul))).elim
  · simp [h0, h1, h2, h3] at hsum'; exact (hA hsum').elim
  · simp [h0, h1, h2, h3] at hsum'
    have hEq := hadd_eq _ _ hsum'
    have hmul : B * C = A * A := by
      have := congrArg (· * A) hEq
      rw [div_mul_cancel₀ _ hA] at this
      exact this.symm
    exact (hC5 (eq_div_of_mul_eq hB0 (by rw [mul_comm]; exact hmul))).elim
  · simp [h0, h1, h2, h3] at hsum'; exact (hCA (hadd_eq _ _ hsum').symm).elim
  · simp [h0, h1, h2, h3] at hsum'
    have hmul : (A + B) * C = A * A := by
      have h1' : (A + C) * A = B * C := by
        have := congrArg (· * A) (hadd_eq _ _ hsum')
        rwa [div_mul_cancel₀ _ hA] at this
      have h2' : (A + B) * C + A * A = (A + C) * A + B * C := by ring
      rw [h1', char2_add_self] at h2'
      exact hadd_eq _ _ h2'
    exact (hC7 (eq_div_of_mul_eq hAB_ne (by rw [mul_comm]; exact hmul))).elim
  · simp [h0, h1, h2, h3] at hsum'; exact (hBA (hadd_eq _ _ hsum').symm).elim
  · simp [h0, h1, h2, h3] at hsum'
    have h1' : (A + B) * A = B * C := by
      have := congrArg (· * A) (hadd_eq _ _ hsum')
      rwa [div_mul_cancel₀ _ hA] at this
    have h2' : B * (A * A / B + A) = (A + B) * A := by
      rw [mul_add, mul_div_cancel₀ _ hB0]; ring
    exact (hC6 (mul_left_cancel₀ hB0 (h1'.symm.trans h2'.symm))).elim
  · simp [h0, h1, h2, h3] at hsum'; exact (hCAB (hadd_eq _ _ hsum').symm).elim
  · simp [h0, h1, h2, h3] at hsum'
    have h1' : (A + B + C) * A = B * C := by
      have := congrArg (· * A) (hadd_eq _ _ hsum')
      rwa [div_mul_cancel₀ _ hA] at this
    have h2' : (A + B) * C = (A + B) * A := by
      have h3' : (A + B) * C + (A + B) * A = (A + B + C) * A + B * C := by ring
      rw [h1', char2_add_self] at h3'
      exact hadd_eq _ _ h3'
    exact (hCA (mul_left_cancel₀ hAB_ne h2')).elim

section FieldMaximal

variable {K : Type} [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K]

private def Feasible (Z : Finset K) : Prop :=
  (0 : K) ∉ Z ∧
  ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[F] F)),
    ∀ z ∈ Z,
      let H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) F := fun i j => f i (z⁻¹ * u j)
      H (0, 0) (0, 0) + H (0, 1) (0, 1) +
      H (0, 0) (0, 0) * H (0, 1) (0, 1) + H (0, 0) (0, 1) * H (0, 1) (0, 0) ≠ 0

private def Maximal (Z : Finset K) : Prop :=
  Feasible Z ∧ ∀ z : K, z ≠ 0 → z ∉ Z → ¬ Feasible (insert z Z)

private noncomputable def Knz [Fintype K] : Finset K := Finset.univ.erase 0

private lemma mem_Knz [Fintype K] (z : K) : z ∈ (Knz (K := K)) ↔ z ≠ 0 := by
  simp [Knz]

private lemma card_Knz [Fintype K] : (Knz (K := K)).card = 2 ^ Module.finrank F K - 1 := by
  let : Fintype (K →ₗ[F] F) := Fintype.ofEquiv _ (dualEquivFun K).symm
  rw [Knz, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, (dual_card_eq (K := K)).1]

private noncomputable def MaxSet [Fintype K] : Finset (Finset K) := by
  classical
  exact (Knz (K := K)).powerset.filter Maximal

private lemma mem_MaxSet [Fintype K] (S : Finset K) : S ∈ (MaxSet (K := K)) ↔ Maximal S := by
  classical
  unfold MaxSet
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact And.right
  · intro hM
    exact ⟨fun z hz => (mem_Knz z).mpr (fun h0 => hM.1.1 (h0 ▸ hz)), hM⟩

private lemma Feasible_sub {Z Z' : Finset K} (hZ : Feasible Z) (hsub : Z' ⊆ Z) : Feasible Z' := by
  rcases hZ with ⟨h0, u, f, huf⟩
  exact ⟨fun h => h0 (hsub h), u, f, fun z hz => huf z (hsub hz)⟩

private lemma Feasible_two (α β : K →ₗ[F] F) (hα : α ≠ 0)
    (Z : Finset K) (h0Z : (0 : K) ∉ Z) (hav : ∀ z ∈ Z, α z⁻¹ ≠ 0 ∨ β z⁻¹ ≠ 0) :
    Feasible Z := by
  rcases exists_uf_of_two_forms α β hα with ⟨u, f, huf⟩
  refine ⟨h0Z, u, f, fun z hz => ?_⟩
  dsimp only; rw [huf z⁻¹]
  exact (zmod2_or_ne_zero _ _).mpr (hav z hz)

private lemma Feasible_scale (c : K) (hc : c ≠ 0) (Z : Finset K) (hZ : Feasible Z) :
    Feasible (Z.image (fun z => c * z)) := by
  rcases hZ with ⟨h0Z, u, f, huf⟩
  refine ⟨?_, fun p => c * u p, f, ?_⟩
  · intro h0
    rcases Finset.mem_image.mp h0 with ⟨z, hz, hcz⟩
    rcases mul_eq_zero.mp hcz with rfl | rfl
    · exact hc rfl
    · exact h0Z hz
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    have hmul : ∀ p, (c * z)⁻¹ * (c * u p) = z⁻¹ * u p := by
      intro p
      calc (c * z)⁻¹ * (c * u p) = (c⁻¹ * c) * (z⁻¹ * u p) := by rw [mul_inv]; ring
        _ = z⁻¹ * u p := by rw [inv_mul_cancel₀ hc, one_mul]
    dsimp only
    simp_rw [hmul]
    exact huf z hz

private lemma Maximal_scale (c : K) (hc : c ≠ 0) (S : Finset K) (hS : Maximal S) :
    Maximal (S.image (fun z => c * z)) := by
  rcases hS with ⟨hF, hM⟩
  refine ⟨Feasible_scale c hc S hF, fun w hw0 hwS hFins => ?_⟩
  have hinv := Feasible_scale c⁻¹ (inv_ne_zero hc) (insert w (S.image (fun z => c * z))) hFins
  have heq : (insert w (S.image (fun z => c * z))).image (fun z => c⁻¹ * z) = insert (c⁻¹ * w) S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_insert]
    constructor
    · rintro ⟨y, rfl | ⟨z, hz, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · right; rwa [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    · rintro (rfl | hxS)
      · exact ⟨w, Or.inl rfl, rfl⟩
      · exact ⟨c * x, Or.inr ⟨x, hxS, rfl⟩, by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]⟩
  rw [heq] at hinv
  have hcw0 : c⁻¹ * w ≠ 0 := mul_ne_zero (inv_ne_zero hc) hw0
  have hcwS : c⁻¹ * w ∉ S := fun h => hwS (Finset.mem_image.mpr ⟨c⁻¹ * w, h, by
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]⟩)
  exact hM (c⁻¹ * w) hcw0 hcwS hinv

private lemma Feasible_in_MaxSet [Fintype K] (Z : Finset K) (hFZ : Feasible Z) :
    ∃ S ∈ (MaxSet (K := K)), Z ⊆ S := by
  classical
  let Cands := (Knz (K := K)).powerset.filter (fun S => Z ⊆ S ∧ Feasible S)
  have hne : Cands.Nonempty := ⟨Z, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (fun z hz => (mem_Knz z).mpr (fun h0 => hFZ.1 (h0 ▸ hz))),
     Finset.Subset.refl Z, hFZ⟩⟩
  rcases Finset.exists_max_image Cands Finset.card hne with ⟨S, hSC, hSmax⟩
  rcases Finset.mem_filter.mp hSC with ⟨_, hZS, hFS⟩
  refine ⟨S, (mem_MaxSet S).mpr ⟨hFS, fun z hz0 hzS hFins => ?_⟩, hZS⟩
  have hinsC : insert z S ∈ Cands := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (fun w hw => (mem_Knz w).mpr (fun h0 => hFins.1 (h0 ▸ hw))),
     le_trans hZS (Finset.subset_insert z S), hFins⟩
  have hle := hSmax (insert z S) hinsC
  rw [Finset.card_insert_of_notMem hzS] at hle
  omega

private noncomputable def supp3 [Fintype K] (tr : K →ₗ[F] F) (t : K × K × K) : Finset K :=
  (Knz (K := K)).filter (fun z =>
    Q4 (mulForm tr t.2.1) (mulForm tr (t.2.1 * t.1))
       (mulForm tr t.2.2) (mulForm tr (t.2.2 * t.1)) z⁻¹ ≠ 0)

private lemma supp3_feasible [Fintype K] (tr : K →ₗ[F] F) (t : K × K × K) :
    Feasible (supp3 tr t) := by
  rcases t with ⟨u1, r0, r1⟩
  refine ⟨fun h => (mem_Knz 0).mp (Finset.mem_filter.mp h).1 rfl,
          fun p => if p.2 = 0 then 1 else u1,
          fun p => if p.2 = 0 then mulForm tr r0 else mulForm tr r1, ?_⟩
  intro z hz
  have hq := (Finset.mem_filter.mp hz).2
  have hmul : ∀ (r u x : K), (mulForm tr r) (x * u) = (mulForm tr (r * u)) x := by
    intro r u x; dsimp only [mulForm, LinearMap.coe_mk, AddHom.coe_mk]; congr 1; ring
  dsimp only
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, mul_one]
  rw [hmul r0 u1 z⁻¹, hmul r1 u1 z⁻¹]
  exact hq

private lemma MaxSet_in_supp3 [Fintype K] (tr : K →ₗ[F] F) (htr : tr ≠ 0)
    (S : Finset K) (hS : S ∈ (MaxSet (K := K))) :
    ∃ t : K × K × K, S = supp3 tr t := by
  have htr_bij := mulForm_bijective tr htr
  have hM := (mem_MaxSet S).mp hS
  rcases hM.1 with ⟨h0S, u, f, huf⟩
  rcases htr_bij.2 (f (0, 0)) with ⟨r0, hr0⟩
  rcases htr_bij.2 (f (0, 1)) with ⟨r1, hr1⟩
  have hEq_of_sub : ∀ t : K × K × K, S ⊆ supp3 tr t → S = supp3 tr t := by
    intro t hsub
    apply Finset.Subset.antisymm hsub
    intro z hz
    by_contra hzS
    have hz0 : z ≠ 0 := (mem_Knz z).mp (Finset.mem_filter.mp hz).1
    exact hM.2 z hz0 hzS (Feasible_sub (supp3_feasible tr t) (Finset.insert_subset hz hsub))
  by_cases hu0 : u (0, 0) = 0
  · refine ⟨(0, r1 * u (0, 1), 0), hEq_of_sub _ (fun z hz => ?_)⟩
    rw [supp3, Finset.mem_filter]
    refine ⟨(mem_Knz z).mpr (fun h0 => h0S (h0 ▸ hz)), ?_⟩
    have hval := huf z hz
    dsimp only at hval
    rw [hu0, mul_zero, map_zero, map_zero] at hval
    simp only [zero_add, zero_mul, add_zero] at hval
    have hd_eq : f (0, 1) (z⁻¹ * u (0, 1)) = mulForm tr (r1 * u (0, 1)) z⁻¹ := by
      rw [← hr1]; dsimp only [mulForm, LinearMap.coe_mk, AddHom.coe_mk]; congr 1; ring
    rw [hd_eq] at hval
    unfold Q4
    simp only [mul_zero]
    have h0f : mulForm tr 0 z⁻¹ = 0 := by simp [mulForm]
    rw [h0f]
    simpa using hval
  · refine ⟨(u (0, 1) / u (0, 0), r0 * u (0, 0), r1 * u (0, 0)), hEq_of_sub _ (fun z hz => ?_)⟩
    rw [supp3, Finset.mem_filter]
    refine ⟨(mem_Knz z).mpr (fun h0 => h0S (h0 ▸ hz)), ?_⟩
    have hval := huf z hz
    dsimp only at hval
    have h00 : f (0, 0) (z⁻¹ * u (0, 0)) = mulForm tr (r0 * u (0, 0)) z⁻¹ := by
      rw [← hr0]; dsimp only [mulForm, LinearMap.coe_mk, AddHom.coe_mk]; congr 1; ring
    have h01 : f (0, 0) (z⁻¹ * u (0, 1)) = mulForm tr (r0 * u (0, 0) * (u (0, 1) / u (0, 0))) z⁻¹ := by
      rw [← hr0, mul_assoc, mul_div_cancel₀ _ hu0]
      dsimp only [mulForm, LinearMap.coe_mk, AddHom.coe_mk]; congr 1; ring
    have h10 : f (0, 1) (z⁻¹ * u (0, 0)) = mulForm tr (r1 * u (0, 0)) z⁻¹ := by
      rw [← hr1]; dsimp only [mulForm, LinearMap.coe_mk, AddHom.coe_mk]; congr 1; ring
    have h11 : f (0, 1) (z⁻¹ * u (0, 1)) = mulForm tr (r1 * u (0, 0) * (u (0, 1) / u (0, 0))) z⁻¹ := by
      rw [← hr1, mul_assoc, mul_div_cancel₀ _ hu0]
      dsimp only [mulForm, LinearMap.coe_mk, AddHom.coe_mk]; congr 1; ring
    rw [h00, h01, h10, h11] at hval
    exact hval

private lemma MaxSet_card_le [Fintype K] (tr : K →ₗ[F] F) (htr : tr ≠ 0) :
    (MaxSet (K := K)).card ≤ 2 ^ (3 * Module.finrank F K) := by
  let : Fintype (K →ₗ[F] F) := Fintype.ofEquiv _ (dualEquivFun K).symm
  have hcardK : Fintype.card K = 2 ^ Module.finrank F K := (dual_card_eq (K := K)).1
  have hsub : (MaxSet (K := K)) ⊆ Finset.univ.image (supp3 tr) := by
    intro S hS
    rcases MaxSet_in_supp3 tr htr S hS with ⟨t, rfl⟩
    exact Finset.mem_image_of_mem (supp3 tr) (Finset.mem_univ t)
  calc (MaxSet (K := K)).card
      ≤ (Finset.univ.image (supp3 tr)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (K × K × K)).card := Finset.card_image_le
    _ = Fintype.card (K × K × K) := Finset.card_univ
    _ = (2 ^ Module.finrank F K) * ((2 ^ Module.finrank F K) * (2 ^ Module.finrank F K)) := by
        simp [Fintype.card_prod, hcardK]
    _ = 2 ^ (3 * Module.finrank F K) := by rw [← pow_add, ← pow_add]; congr 1; omega

private lemma diff_ge_delta [Fintype K] (tr : K →ₗ[F] F) (htr : tr ≠ 0)
    (hk3 : 3 ≤ Module.finrank F K) (S T : Finset K)
    (hS : S ∈ (MaxSet (K := K))) (hT : T ∈ (MaxSet (K := K))) (hne : S ≠ T) :
    2 ^ (Module.finrank F K - 4) ≤ (S \ T).card := by
  set k := Module.finrank F K
  have hnotSub : ¬ S ⊆ T := by
    intro hsub
    have hMS := (mem_MaxSet S).mp hS
    have hMT := (mem_MaxSet T).mp hT
    apply hne
    apply Finset.Subset.antisymm hsub
    intro z hzT
    by_contra hzS
    exact hMS.2 z (fun h0 => hMT.1.1 (h0 ▸ hzT)) hzS
      (Feasible_sub hMT.1 (Finset.insert_subset hzT hsub))
  rw [Finset.not_subset] at hnotSub
  rcases hnotSub with ⟨z0, hz0S, hz0T⟩
  by_cases hk3eq : k = 3
  · have h1 : 2 ^ (k - 4) = 1 := by simp [hk3eq]
    rw [h1]
    exact Finset.card_pos.mpr ⟨z0, Finset.mem_sdiff.mpr ⟨hz0S, hz0T⟩⟩
  · have hk4 : 4 ≤ k := by omega
    rcases MaxSet_in_supp3 tr htr S hS with ⟨tS, rfl⟩
    rcases MaxSet_in_supp3 tr htr T hT with ⟨tT, rfl⟩
    have hz0ne : z0 ≠ 0 := (mem_Knz z0).mp (Finset.mem_filter.mp hz0S).1
    have hqS : Q4 (mulForm tr tS.2.1) (mulForm tr (tS.2.1 * tS.1))
                  (mulForm tr tS.2.2) (mulForm tr (tS.2.2 * tS.1)) z0⁻¹ ≠ 0 :=
      (Finset.mem_filter.mp hz0S).2
    have hqT : Q4 (mulForm tr tT.2.1) (mulForm tr (tT.2.1 * tT.1))
                  (mulForm tr tT.2.2) (mulForm tr (tT.2.2 * tT.1)) z0⁻¹ = 0 := by
      by_contra hne0
      exact hz0T (Finset.mem_filter.mpr ⟨(mem_Knz z0).mpr hz0ne, hne0⟩)
    have hw := Q4_diff_weight_ge
      (mulForm tr tS.2.1) (mulForm tr (tS.2.1 * tS.1)) (mulForm tr tS.2.2) (mulForm tr (tS.2.2 * tS.1))
      (mulForm tr tT.2.1) (mulForm tr (tT.2.1 * tT.1)) (mulForm tr tT.2.2) (mulForm tr (tT.2.2 * tT.1))
      ⟨z0⁻¹, hqS, hqT⟩
    have hbij : (Finset.univ.filter (fun x : K =>
        Q4 (mulForm tr tS.2.1) (mulForm tr (tS.2.1 * tS.1)) (mulForm tr tS.2.2) (mulForm tr (tS.2.2 * tS.1)) x ≠ 0 ∧
        Q4 (mulForm tr tT.2.1) (mulForm tr (tT.2.1 * tT.1)) (mulForm tr tT.2.2) (mulForm tr (tT.2.2 * tT.1)) x = 0)).card =
        (supp3 tr tS \ supp3 tr tT).card := by
      refine Finset.card_bij (fun x _ => x⁻¹) ?_ ?_ ?_
      · intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩
        have hx0 : x ≠ 0 := fun h0 => by subst h0; exact h1 (Q4_zero _ _ _ _)
        rw [Finset.mem_sdiff, supp3, supp3, Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨(mem_Knz _).mpr (inv_ne_zero hx0), by rwa [inv_inv]⟩, fun h => ?_⟩
        rw [inv_inv] at h; exact h.2 h2
      · intro x1 _ x2 _ hEq; exact inv_injective hEq
      · intro z hz
        rcases Finset.mem_sdiff.mp hz with ⟨hzS, hzT⟩
        have hz0 : z ≠ 0 := (mem_Knz z).mp (Finset.mem_filter.mp hzS).1
        refine ⟨z⁻¹, ?_, inv_inv z⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (Finset.mem_filter.mp hzS).2, ?_⟩
        by_contra hne0
        exact hzT (Finset.mem_filter.mpr ⟨(mem_Knz z).mpr hz0, hne0⟩)
    rw [hbij] at hw
    have h2k : 2 ^ k = 16 * 2 ^ (k - 4) := by
      have h16 : (16 : ℕ) = 2 ^ 4 := by decide
      rw [h16, ← pow_add]; congr 1; omega
    change 2 ^ k ≤ 16 * (supp3 tr tS \ supp3 tr tT).card at hw
    rw [h2k] at hw
    omega

private noncomputable def M_c2 [Fintype K] (tr : K →ₗ[F] F) (A B : K) : Finset K :=
  (Knz (K := K)).filter (fun z => mulForm tr A z⁻¹ ≠ 0 ∨ mulForm tr B z⁻¹ ≠ 0)

private lemma M_c2_props [Fintype K] (tr : K →ₗ[F] F) (htr : tr ≠ 0)
    (hk3 : 3 ≤ Module.finrank F K) (A B : K) (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A ≠ B) :
    M_c2 tr A B ∈ (MaxSet (K := K)) ∧ (M_c2 tr A B).card = 3 * 2 ^ (Module.finrank F K - 2) := by
  let : Fintype (K →ₗ[F] F) := Fintype.ofEquiv _ (dualEquivFun K).symm
  have hcardK : Fintype.card K = 2 ^ Module.finrank F K := (dual_card_eq (K := K)).1
  have htr_bij := mulForm_bijective tr htr
  have hind : LinearIndependent F ![mulForm tr A, mulForm tr B] := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum
    rw [Fin.sum_univ_two] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    have hlin : mulForm tr (c 0 • A + c 1 • B) = 0 := by
      ext x; have hx := LinearMap.congr_fun hsum x
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply] at hx
      simpa [mulForm, add_mul, smul_mul_assoc, map_add, map_smul] using hx
    have h0 : c 0 • A + c 1 • B = 0 := htr_bij.1 (by rw [hlin]; ext x; simp [mulForm])
    rcases zmod2_cases (c 0) with h0c | h0c <;> rcases zmod2_cases (c 1) with h1c | h1c
    · intro i; fin_cases i <;> assumption
    · simp [h0c, h1c] at h0; exact (hB h0).elim
    · simp [h0c, h1c] at h0; exact (hA h0).elim
    · simp [h0c, h1c] at h0
      exact (hAB (by calc A = (A + B) + B := by rw [add_assoc, char2_add_self, add_zero]
                          _ = B := by rw [h0, zero_add])).elim
  have hsurj := surj_of_linIndep_forms ![mulForm tr A, mulForm tr B] hind
  rcases hsurj ![1, 0] with ⟨e1, he1⟩
  rcases hsurj ![0, 1] with ⟨e2, he2⟩
  have hAe1 : mulForm tr A e1 = 1 := congrFun he1 0
  have hBe1 : mulForm tr B e1 = 0 := congrFun he1 1
  have hAe2 : mulForm tr A e2 = 0 := congrFun he2 0
  have hBe2 : mulForm tr B e2 = 1 := congrFun he2 1
  let W : Submodule F K := LinearMap.ker (mulForm tr A) ⊓ LinearMap.ker (mulForm tr B)
  have hmemW : ∀ x : K, x ∈ W ↔ mulForm tr A x = 0 ∧ mulForm tr B x = 0 := by
    intro x; simp [W, LinearMap.mem_ker]
  have he1W : e1 ∉ W := fun h => by have := ((hmemW e1).mp h).1; rw [hAe1] at this; exact absurd this (by decide)
  have he2W : e2 ∉ W := fun h => by have := ((hmemW e2).mp h).2; rw [hBe2] at this; exact absurd this (by decide)
  have he12W : e1 + e2 ∉ W := fun h => by
    have := ((hmemW (e1 + e2)).mp h).1; simp [map_add, hAe1, hAe2] at this
  have hAform_ne : mulForm tr A ≠ 0 := fun h => by
    have := LinearMap.congr_fun h e1; simp only [hAe1, LinearMap.zero_apply] at this
    exact absurd this (by decide)
  have hFeas : Feasible (M_c2 tr A B) := Feasible_two (mulForm tr A) (mulForm tr B) hAform_ne
    (M_c2 tr A B) (fun h => (mem_Knz 0).mp (Finset.mem_filter.mp h).1 rfl)
    (fun z hz => (Finset.mem_filter.mp hz).2)
  have hMax : Maximal (M_c2 tr A B) := by
    refine ⟨hFeas, fun z hz0 hzM hFins => ?_⟩
    rcases hFins with ⟨_, u, f, huf⟩
    let mkL : (K →ₗ[F] F) → K → (K →ₗ[F] F) := fun g t =>
      { toFun := fun x => g (x * t)
        map_add' := fun x y => by rw [add_mul, map_add]
        map_smul' := fun r x => by simp [map_smul] }
    let a' := mkL (f (0, 0)) (u (0, 0))
    let b' := mkL (f (0, 0)) (u (0, 1))
    let c' := mkL (f (0, 1)) (u (0, 0))
    let d' := mkL (f (0, 1)) (u (0, 1))
    have hWc : ∀ x : K, x ∉ W → Q4 a' b' c' d' x ≠ 0 := by
      intro x hxW
      have hx0 : x ≠ 0 := fun h0 => hxW (h0 ▸ W.zero_mem)
      have hmem : x⁻¹ ∈ M_c2 tr A B := by
        rw [M_c2, Finset.mem_filter]
        refine ⟨(mem_Knz _).mpr (inv_ne_zero hx0), ?_⟩
        rw [inv_inv]
        by_contra hboth; push Not at hboth
        exact hxW ((hmemW x).mpr hboth)
      have := huf x⁻¹ (Finset.mem_insert_of_mem hmem)
      rwa [inv_inv] at this
    have hW0 := Q4_eq_zero_on_W a' b' c' d' W e1 e2 he1W he2W he12W hWc
    have hzW : z⁻¹ ∈ W := by
      rw [hmemW]
      by_contra hnot
      have hor : mulForm tr A z⁻¹ ≠ 0 ∨ mulForm tr B z⁻¹ ≠ 0 := by tauto
      exact hzM (Finset.mem_filter.mpr ⟨(mem_Knz z).mpr hz0, hor⟩)
    exact huf z (Finset.mem_insert_self z _) (hW0 z⁻¹ hzW)
  have hcard : (M_c2 tr A B).card = 3 * 2 ^ (Module.finrank F K - 2) := by
    let Ψ : K →ₗ[F] (Fin 2 → F) := LinearMap.pi ![mulForm tr A, mulForm tr B]
    have h0card := card_fiber_of_surj Ψ hsurj 0
    have h0eq : Finset.univ.filter (fun x : K => Ψ x = 0) =
        Finset.univ.filter (fun x : K => mulForm tr A x = 0 ∧ mulForm tr B x = 0) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ψ, LinearMap.pi_apply]
      constructor
      · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
      · rintro ⟨h1, h2⟩; ext i; fin_cases i <;> assumption
    rw [h0eq] at h0card
    have hbij : (M_c2 tr A B).card =
        (Finset.univ.filter (fun x : K => ¬ (mulForm tr A x = 0 ∧ mulForm tr B x = 0))).card := by
      refine Finset.card_bij (fun z _ => z⁻¹) ?_ ?_ ?_
      · intro z hz
        simp only [M_c2, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rcases hz.2 with h1 | h2 <;> tauto
      · intro z1 _ z2 _ hEq; exact inv_injective hEq
      · intro x hx
        have hnot := (Finset.mem_filter.mp hx).2
        have hx0 : x ≠ 0 := fun h0 => hnot (by subst h0; simp)
        refine ⟨x⁻¹, ?_, inv_inv x⟩
        rw [M_c2, Finset.mem_filter]
        refine ⟨(mem_Knz _).mpr (inv_ne_zero hx0), ?_⟩
        rw [inv_inv]; tauto
    have htot : (Finset.univ.filter (fun x : K => mulForm tr A x = 0 ∧ mulForm tr B x = 0)).card +
        (Finset.univ.filter (fun x : K => ¬ (mulForm tr A x = 0 ∧ mulForm tr B x = 0))).card =
        2 ^ Module.finrank F K := by
      have hdisj : Disjoint (Finset.univ.filter (fun x : K => mulForm tr A x = 0 ∧ mulForm tr B x = 0))
          (Finset.univ.filter (fun x : K => ¬ (mulForm tr A x = 0 ∧ mulForm tr B x = 0))) :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      rw [← Finset.card_union_of_disjoint hdisj]
      have hu : (Finset.univ.filter (fun x : K => mulForm tr A x = 0 ∧ mulForm tr B x = 0)) ∪
          (Finset.univ.filter (fun x : K => ¬ (mulForm tr A x = 0 ∧ mulForm tr B x = 0))) = Finset.univ := by
        ext x; simp [em]
      rw [hu, Finset.card_univ, hcardK]
    have h2k : 2 ^ Module.finrank F K = 4 * 2 ^ (Module.finrank F K - 2) := by
      have h4 : (4 : ℕ) = 2 ^ 2 := by decide
      rw [h4, ← pow_add]; congr 1; omega
    change 4 * _ = 2 ^ Module.finrank F K at h0card
    rw [hbij]; omega
  exact ⟨(mem_MaxSet _).mpr hMax, hcard⟩

private noncomputable def M_r4 [Fintype K] (tr : K →ₗ[F] F) (A B C D : K) : Finset K :=
  (Knz (K := K)).filter (fun z =>
    Q4 (mulForm tr A) (mulForm tr B) (mulForm tr C) (mulForm tr D) z⁻¹ ≠ 0)

private lemma linIndep_mulForm4 (tr : K →ₗ[F] F) (htr : tr ≠ 0) (A B C D : K)
    (hindK : LinearIndependent F ![A, B, C, D]) :
    LinearIndependent F ![mulForm tr A, mulForm tr B, mulForm tr C, mulForm tr D] := by
  have htr_bij := mulForm_bijective tr htr
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  have hlin : mulForm tr (∑ i : Fin 4, c i • ![A, B, C, D] i) = 0 := by
    ext x
    have hx := LinearMap.congr_fun hsum x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at hx
    rw [Fin.sum_univ_four] at hx ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx ⊢
    simpa [mulForm, add_mul, smul_mul_assoc, map_add, map_smul] using hx
  have h0 : ∑ i : Fin 4, c i • ![A, B, C, D] i = 0 :=
    htr_bij.1 (by rw [hlin]; ext x; simp [mulForm])
  rw [Fintype.linearIndependent_iff] at hindK
  exact hindK c h0

private lemma M_r4_props [Fintype K] (tr : K →ₗ[F] F) (htr : tr ≠ 0)
    (hk4 : 4 ≤ Module.finrank F K) (A B C D : K) (hAD : A * D = B * C)
    (hindK : LinearIndependent F ![A, B, C, D]) :
    M_r4 tr A B C D ∈ (MaxSet (K := K)) ∧ (M_r4 tr A B C D).card = 10 * 2 ^ (Module.finrank F K - 4) := by
  classical
  set k := Module.finrank F K
  let : Fintype (K →ₗ[F] F) := Fintype.ofEquiv _ (dualEquivFun K).symm
  have hcardK : Fintype.card K = 2 ^ k := (dual_card_eq (K := K)).1
  have hA_ne : A ≠ 0 := by have := hindK.ne_zero (0 : Fin 4); simpa using this
  have hindF := linIndep_mulForm4 tr htr A B C D hindK
  let Ψ : K →ₗ[F] (Fin 4 → F) :=
    LinearMap.pi ![mulForm tr A, mulForm tr B, mulForm tr C, mulForm tr D]
  have hsurj : Function.Surjective Ψ := surj_of_linIndep_forms _ hindF
  have hFeas : Feasible (M_r4 tr A B C D) := by
    refine ⟨fun h => (mem_Knz 0).mp (Finset.mem_filter.mp h).1 rfl,
            fun p => if p.2 = 0 then A else B,
            fun p => if p.2 = 0 then tr else mulForm tr (C / A), ?_⟩
    intro z hz
    have hq := (Finset.mem_filter.mp hz).2
    have h00 : tr (z⁻¹ * A) = mulForm tr A z⁻¹ := by dsimp [mulForm]; congr 1; ring
    have h01 : tr (z⁻¹ * B) = mulForm tr B z⁻¹ := by dsimp [mulForm]; congr 1; ring
    have h10 : mulForm tr (C / A) (z⁻¹ * A) = mulForm tr C z⁻¹ := by
      dsimp [mulForm]; congr 1
      calc (C / A) * (z⁻¹ * A) = ((C / A) * A) * z⁻¹ := by ring
        _ = C * z⁻¹ := by rw [div_mul_cancel₀ _ hA_ne]
    have h11 : mulForm tr (C / A) (z⁻¹ * B) = mulForm tr D z⁻¹ := by
      dsimp [mulForm]; congr 1
      have hD : C / A * B = D := by
        apply mul_left_cancel₀ hA_ne
        calc A * (C / A * B) = (A * (C / A)) * B := by ring
          _ = C * B := by rw [mul_div_cancel₀ _ hA_ne]
          _ = B * C := mul_comm C B
          _ = A * D := hAD.symm
      calc (C / A) * (z⁻¹ * B) = (C / A * B) * z⁻¹ := by ring
        _ = D * z⁻¹ := by rw [hD]
    dsimp only
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [h00, h01, h10, h11]
    exact hq
  have h2k : 2 ^ k = 16 * 2 ^ (k - 4) := by
    have h16 : (16 : ℕ) = 2 ^ 4 := by decide
    rw [h16, ← pow_add]; congr 1; omega
  have hZ_card : (Finset.univ.filter (fun x : K => q0F (Ψ x) = 0)).card = 6 * 2 ^ (k - 4) := by
    have hpre := card_preimage_eq_mul_ker Ψ (fun v => q0F v = 0)
    have hrange : LinearMap.range Ψ = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hcardR : Fintype.card (LinearMap.range Ψ) = 16 := by
      let eR : (LinearMap.range Ψ) ≃ (Fin 4 → F) :=
        { toFun := Subtype.val
          invFun := fun v => ⟨v, hsurj v⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr eR]; simp [F]
    have hcardZ0 : (Finset.univ.filter (fun v : LinearMap.range Ψ => q0F v.1 = 0)).card = 6 := by
      have hbij : (Finset.univ.filter (fun v : LinearMap.range Ψ => q0F v.1 = 0)).card =
          (Finset.univ.filter (fun x : Fin 16 => q0b x = false)).card := by
        refine Finset.card_bij (fun v _ => e16 v.1) ?_ ?_ ?_
        · intro v hv
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (q0F_iff_q0b v.1).mp (Finset.mem_filter.mp hv).2⟩
        · intro v1 _ v2 _ hEq; exact Subtype.ext (e16.injective hEq)
        · intro x hx
          have hmem : e16.symm x ∈ LinearMap.range Ψ := by rw [hrange]; trivial
          refine ⟨⟨e16.symm x, hmem⟩, ?_, e16.apply_symm_apply x⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (q0F_iff_q0b _).mpr (by rw [e16.apply_symm_apply]; exact (Finset.mem_filter.mp hx).2)⟩
      rw [hbij]; decide
    rw [hcardR, hcardZ0, hcardK, h2k] at hpre
    omega
  have hM_card : (M_r4 tr A B C D).card = 10 * 2 ^ (k - 4) := by
    have hbij : (M_r4 tr A B C D).card =
        (Finset.univ.filter (fun x : K => q0F (Ψ x) ≠ 0)).card := by
      refine Finset.card_bij (fun z _ => z⁻¹) ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
      · intro z1 _ z2 _ hEq; exact inv_injective hEq
      · intro x hx
        have hne := (Finset.mem_filter.mp hx).2
        have hx0 : x ≠ 0 := fun h0 => hne (by subst h0; simp [q0F])
        refine ⟨x⁻¹, ?_, inv_inv x⟩
        rw [M_r4, Finset.mem_filter]
        exact ⟨(mem_Knz _).mpr (inv_ne_zero hx0), by rw [inv_inv]; exact hne⟩
    have htot : (Finset.univ.filter (fun x : K => q0F (Ψ x) = 0)).card +
        (Finset.univ.filter (fun x : K => q0F (Ψ x) ≠ 0)).card = 2 ^ k := by
      have hdisj : Disjoint (Finset.univ.filter (fun x : K => q0F (Ψ x) = 0))
          (Finset.univ.filter (fun x : K => q0F (Ψ x) ≠ 0)) :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      rw [← Finset.card_union_of_disjoint hdisj]
      have hu : (Finset.univ.filter (fun x : K => q0F (Ψ x) = 0)) ∪
          (Finset.univ.filter (fun x : K => q0F (Ψ x) ≠ 0)) = Finset.univ := by
        ext x; simp [em]
      rw [hu, Finset.card_univ, hcardK]
    rw [hbij]; omega
  have hMax : Maximal (M_r4 tr A B C D) := by
    refine ⟨hFeas, fun z0 hz0 hzM hFins => ?_⟩
    rcases hFins with ⟨_, u, f, huf⟩
    let mkL : (K →ₗ[F] F) → K → (K →ₗ[F] F) := fun g t =>
      { toFun := fun x => g (x * t)
        map_add' := fun x y => by rw [add_mul, map_add]
        map_smul' := fun r x => by simp [map_smul] }
    let a' := mkL (f (0, 0)) (u (0, 0))
    let b' := mkL (f (0, 0)) (u (0, 1))
    let c' := mkL (f (0, 1)) (u (0, 0))
    let d' := mkL (f (0, 1)) (u (0, 1))
    let Ψ' : K →ₗ[F] (Fin 4 → F) := LinearMap.pi ![a', b', c', d']
    have hZsub : Finset.univ.filter (fun x : K => q0F (Ψ' x) = 0) ⊆
        Finset.univ.filter (fun x : K => q0F (Ψ x) = 0) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hne0
      have hx0 : x ≠ 0 := fun h0 => hne0 (by subst h0; simp [q0F])
      have hmem : x⁻¹ ∈ M_r4 tr A B C D := Finset.mem_filter.mpr
        ⟨(mem_Knz _).mpr (inv_ne_zero hx0), by rw [inv_inv]; exact hne0⟩
      have hq' := huf x⁻¹ (Finset.mem_insert_of_mem hmem)
      rw [inv_inv] at hq'
      exact hq' hx.2
    have hmiss : z0⁻¹ ∈ Finset.univ.filter (fun x : K => q0F (Ψ x) = 0) ∧
        z0⁻¹ ∉ Finset.univ.filter (fun x : K => q0F (Ψ' x) = 0) := by
      constructor
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hne0
        exact hzM (Finset.mem_filter.mpr ⟨(mem_Knz z0).mpr hz0, hne0⟩)
      · intro hmem
        exact huf z0 (Finset.mem_insert_self z0 _) (Finset.mem_filter.mp hmem).2
    have hlt : (Finset.univ.filter (fun x : K => q0F (Ψ' x) = 0)).card <
        (Finset.univ.filter (fun x : K => q0F (Ψ x) = 0)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_of_subset hZsub |>.mpr ⟨z0⁻¹, hmiss.1, hmiss.2⟩)
    have hpre' := card_preimage_eq_mul_ker Ψ' (fun v => q0F v = 0)
    have hR'pos : 0 < Fintype.card (LinearMap.range Ψ') := Fintype.card_pos_iff.mpr ⟨0⟩
    rcases q0F_subspace_dichotomy (LinearMap.range Ψ') with hge | ⟨heq4, hclosed⟩
    · have hmul : 3 * 2 ^ k * Fintype.card (LinearMap.range Ψ') ≤
          8 * (Finset.univ.filter (fun x : K => q0F (Ψ' x) = 0)).card * Fintype.card (LinearMap.range Ψ') := by
        calc 3 * 2 ^ k * Fintype.card (LinearMap.range Ψ')
            = 3 * Fintype.card (LinearMap.range Ψ') * Fintype.card K := by rw [hcardK]; ring
          _ ≤ 8 * (Finset.univ.filter (fun v : LinearMap.range Ψ' => q0F v.1 = 0)).card * Fintype.card K :=
              Nat.mul_le_mul_right _ hge
          _ = 8 * ((Finset.univ.filter (fun v : LinearMap.range Ψ' => q0F v.1 = 0)).card * Fintype.card K) := by ring
          _ = 8 * ((Finset.univ.filter (fun x : K => q0F (Ψ' x) = 0)).card * Fintype.card (LinearMap.range Ψ')) := by rw [hpre']
          _ = 8 * (Finset.univ.filter (fun x : K => q0F (Ψ' x) = 0)).card * Fintype.card (LinearMap.range Ψ') := by ring
      have h3le : 3 * 2 ^ k ≤ 8 * (Finset.univ.filter (fun x : K => q0F (Ψ' x) = 0)).card :=
        Nat.le_of_mul_le_mul_right hmul hR'pos
      omega
    · let Z' := Finset.univ.filter (fun x : K => q0F (Ψ' x) = 0)
      have hZ'card : 4 * Z'.card = 2 ^ k := by
        have hmul : 4 * Z'.card * Fintype.card (LinearMap.range Ψ') =
            2 ^ k * Fintype.card (LinearMap.range Ψ') := by
          calc 4 * Z'.card * Fintype.card (LinearMap.range Ψ')
              = 4 * (Z'.card * Fintype.card (LinearMap.range Ψ')) := by ring
            _ = 4 * ((Finset.univ.filter (fun v : LinearMap.range Ψ' => q0F v.1 = 0)).card * Fintype.card K) := by rw [hpre']
            _ = (4 * (Finset.univ.filter (fun v : LinearMap.range Ψ' => q0F v.1 = 0)).card) * Fintype.card K := by ring
            _ = Fintype.card (LinearMap.range Ψ') * Fintype.card K := by rw [heq4]
            _ = 2 ^ k * Fintype.card (LinearMap.range Ψ') := by rw [hcardK, mul_comm]
        exact Nat.eq_of_mul_eq_mul_right hR'pos hmul
      have hZ'add : ∀ x y : K, x ∈ Z' → y ∈ Z' → x + y ∈ Z' := by
        intro x y hx hy
        rw [Finset.mem_filter] at hx hy ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hcl := hclosed ⟨Ψ' x, ⟨x, rfl⟩⟩ ⟨Ψ' y, ⟨y, rfl⟩⟩ hx.2 hy.2
        rwa [← map_add] at hcl
      let Im : Finset (Fin 16) := Z'.image (fun x => e16 (Ψ x))
      have hIm_le2 : Im.card ≤ 2 := by
        by_contra hgt2
        have hIm_q0 : ∀ m ∈ Im, q0b m = false := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
          exact (q0F_iff_q0b (Ψ x)).mp (Finset.mem_filter.mp (hZsub hx)).2
        have hIm_add : ∀ m1 ∈ Im, ∀ m2 ∈ Im, xor16 m1 m2 ∈ Im := by
          intro m1 hm1 m2 hm2
          rcases Finset.mem_image.mp hm1 with ⟨x1, hx1, rfl⟩
          rcases Finset.mem_image.mp hm2 with ⟨x2, hx2, rfl⟩
          exact Finset.mem_image.mpr ⟨x1 + x2, hZ'add x1 x2 hx1 hx2, by rw [map_add, e16_add]⟩
        have hIm_ne0 : 1 < (Im.erase 0).card := by
          by_cases h0 : (0 : Fin 16) ∈ Im
          · rw [Finset.card_erase_of_mem h0]; omega
          · rw [Finset.erase_eq_of_notMem h0]; omega
        rcases Finset.one_lt_card.mp hIm_ne0 with ⟨u, hu, v, hv, huv⟩
        rcases Finset.mem_erase.mp hu with ⟨hu0, huIm⟩
        rcases Finset.mem_erase.mp hv with ⟨hv0, hvIm⟩
        have hq1 := q0b_no_subspace2 u v hu0 hv0 huv (hIm_q0 u huIm) (hIm_q0 v hvIm)
        have hq0 := hIm_q0 (xor16 u v) (hIm_add u huIm v hvIm)
        rw [hq1] at hq0
        exact absurd hq0 (by decide)
      have hZ'le : Z'.card ≤ Im.card * 2 ^ (k - 4) := by
        have hsub_biU : Z' ⊆ Im.biUnion (fun m => Finset.univ.filter (fun x : K => Ψ x = e16.symm m)) := by
          intro x hx
          rw [Finset.mem_biUnion]
          refine ⟨e16 (Ψ x), Finset.mem_image_of_mem _ hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          exact (e16.symm_apply_apply (Ψ x)).symm
        calc Z'.card
            ≤ (Im.biUnion (fun m => Finset.univ.filter (fun x : K => Ψ x = e16.symm m))).card :=
              Finset.card_le_card hsub_biU
          _ ≤ ∑ m ∈ Im, (Finset.univ.filter (fun x : K => Ψ x = e16.symm m)).card :=
              Finset.card_biUnion_le
          _ = ∑ _m ∈ Im, 2 ^ (k - 4) := by
              refine Finset.sum_congr rfl (fun m _ => ?_)
              have hf := card_fiber_of_surj Ψ hsurj (e16.symm m)
              change 16 * _ = 2 ^ k at hf
              omega
          _ = Im.card * 2 ^ (k - 4) := by rw [Finset.sum_const, smul_eq_mul]
      have hpos : 0 < 2 ^ (k - 4) := pow_pos (by omega) _
      have : Z'.card ≤ 2 * 2 ^ (k - 4) := le_trans hZ'le (Nat.mul_le_mul_right _ hIm_le2)
      omega
  exact ⟨(mem_MaxSet _).mpr hMax, hM_card⟩

private lemma card_insert8_le {α : Type*} [DecidableEq α] (a1 a2 a3 a4 a5 a6 a7 a8 : α) :
    ({a1, a2, a3, a4, a5, a6, a7, a8} : Finset α).card ≤ 8 := by
  have h1 := Finset.card_insert_le a1 {a2, a3, a4, a5, a6, a7, a8}
  have h2 := Finset.card_insert_le a2 {a3, a4, a5, a6, a7, a8}
  have h3 := Finset.card_insert_le a3 {a4, a5, a6, a7, a8}
  have h4 := Finset.card_insert_le a4 {a5, a6, a7, a8}
  have h5 := Finset.card_insert_le a5 {a6, a7, a8}
  have h6 := Finset.card_insert_le a6 {a7, a8}
  have h7 : ({a7, a8} : Finset α).card ≤ 2 := Finset.card_le_two
  omega

private lemma closest_pair [Fintype K] (tr : K →ₗ[F] F) (htr : tr ≠ 0)
    (hk3 : 3 ≤ Module.finrank F K) (hkodd : Module.finrank F K % 2 = 1) :
    ∃ S ∈ (MaxSet (K := K)), ∃ T ∈ (MaxSet (K := K)), S ≠ T ∧ (S \ T).card = 2 ^ (Module.finrank F K - 4) := by
  classical
  set k := Module.finrank F K
  let : Fintype (K →ₗ[F] F) := Fintype.ofEquiv _ (dualEquivFun K).symm
  have hcardK : Fintype.card K = 2 ^ k := (dual_card_eq (K := K)).1
  have htr_bij := mulForm_bijective tr htr
  let basis0 : Module.Basis (Fin k) F K := Module.finBasis F K
  by_cases hk3eq : k = 3
  · have hdelta1 : 2 ^ (k - 4) = 1 := by simp [hk3eq]
    let e0 := basis0 ⟨0, by omega⟩
    let e1 := basis0 ⟨1, by omega⟩
    let e2 := basis0 ⟨2, by omega⟩
    have h01 : e0 ≠ e1 := fun h => by have := congrArg Fin.val (basis0.injective h); dsimp only at this; omega
    have h02 : e0 ≠ e2 := fun h => by have := congrArg Fin.val (basis0.injective h); dsimp only at this; omega
    have hS := M_c2_props tr htr hk3 e0 e1 (basis0.ne_zero _) (basis0.ne_zero _) h01
    have hT := M_c2_props tr htr hk3 e0 e2 (basis0.ne_zero _) (basis0.ne_zero _) h02
    have hind3 : LinearIndependent F ![mulForm tr e0, mulForm tr e1, mulForm tr e2] := by
      rw [Fintype.linearIndependent_iff]
      intro c hsum
      have hlin : mulForm tr (c 0 • e0 + c 1 • e1 + c 2 • e2) = 0 := by
        ext x; have hx := LinearMap.congr_fun hsum x
        rw [Fin.sum_univ_three] at hx
        simp only [LinearMap.add_apply, LinearMap.smul_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, LinearMap.zero_apply] at hx
        simpa [mulForm, add_mul, smul_mul_assoc, map_add, map_smul] using hx
      have h0 : c 0 • e0 + c 1 • e1 + c 2 • e2 = 0 :=
        htr_bij.1 (by rw [hlin]; ext x; simp [mulForm])
      have hbi := basis0.linearIndependent
      rw [Fintype.linearIndependent_iff] at hbi
      let c' : Fin k → F := fun i =>
        if i.val = 0 then c 0 else if i.val = 1 then c 1 else c 2
      have hsum' : ∑ i : Fin k, c' i • basis0 i = 0 := by
        have hk3' : Finset.univ = ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin k)) := by
          ext ⟨j, hj⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq, true_iff]; omega
        rw [hk3', Finset.sum_insert (by simp [Fin.ext_iff]),
            Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
        simpa [c', e0, e1, e2, add_assoc] using h0
      have hc'0 := hbi c' hsum'
      intro i
      fin_cases i
      · simpa [c'] using hc'0 ⟨0, by omega⟩
      · simpa [c'] using hc'0 ⟨1, by omega⟩
      · simpa [c'] using hc'0 ⟨2, by omega⟩
    let Ψ3 : K →ₗ[F] (Fin 3 → F) := LinearMap.pi ![mulForm tr e0, mulForm tr e1, mulForm tr e2]
    have hsurj3 := surj_of_linIndep_forms _ hind3
    have hfib := card_fiber_of_surj Ψ3 hsurj3 ![0, 1, 0]
    have hfib1 : (Finset.univ.filter (fun x : K => Ψ3 x = ![0, 1, 0])).card = 1 := by
      change 8 * _ = 2 ^ k at hfib; rw [hk3eq] at hfib; omega
    have hbij : (M_c2 tr e0 e1 \ M_c2 tr e0 e2).card =
        (Finset.univ.filter (fun x : K => Ψ3 x = ![0, 1, 0])).card := by
      refine Finset.card_bij (fun z _ => z⁻¹) ?_ ?_ ?_
      · intro z hz
        rcases Finset.mem_sdiff.mp hz with ⟨hzS, hzT⟩
        have hz0 : z ≠ 0 := (mem_Knz z).mp (Finset.mem_filter.mp hzS).1
        have hT0 : mulForm tr e0 z⁻¹ = 0 ∧ mulForm tr e2 z⁻¹ = 0 := by
          by_contra hnot
          exact hzT (Finset.mem_filter.mpr ⟨(mem_Knz z).mpr hz0, by tauto⟩)
        have hS1 : mulForm tr e1 z⁻¹ = 1 := by
          rcases (Finset.mem_filter.mp hzS).2 with h0ne' | h1ne'
          · exact (h0ne' hT0.1).elim
          · exact zmod2_eq_one_of_ne_zero h1ne'
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        ext i; fin_cases i
        · exact hT0.1
        · exact hS1
        · exact hT0.2
      · intro z1 _ z2 _ hEq; exact inv_injective hEq
      · intro x hx
        have hΨ := (Finset.mem_filter.mp hx).2
        have hx0 : x ≠ 0 := fun h0 => by
          have h1 := congrFun hΨ 1; subst h0; simp [Ψ3] at h1
        refine ⟨x⁻¹, ?_, inv_inv x⟩
        rw [Finset.mem_sdiff, M_c2, M_c2, Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨(mem_Knz _).mpr (inv_ne_zero hx0),
          Or.inr (by rw [inv_inv]; have h1 := congrFun hΨ 1; simp [Ψ3] at h1; rw [h1]; decide)⟩, ?_⟩
        intro h; rw [inv_inv] at h
        rcases h.2 with h0' | h2'
        · exact h0' (congrFun hΨ 0)
        · exact h2' (congrFun hΨ 2)
    have hneST : M_c2 tr e0 e1 ≠ M_c2 tr e0 e2 := by
      intro hEq; rw [hEq, Finset.sdiff_self, Finset.card_empty] at hbij; omega
    exact ⟨M_c2 tr e0 e1, hS.1, M_c2 tr e0 e2, hT.1, hneST, by rw [hbij, hfib1, hdelta1]⟩
  · have hk5 : 5 ≤ k := by omega
    have hq32 : 32 ≤ 2 ^ k := by
      calc (32 : ℕ) = 2 ^ 5 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk5
    let A : K := 1
    have hA : A ≠ 0 := one_ne_zero
    have hexB : ∃ B : K, B ≠ 0 ∧ B ≠ A := by
      have hlt : ({(0 : K), A} : Finset K).card < (Finset.univ : Finset K).card := by
        rw [Finset.card_univ, hcardK]
        have : ({(0 : K), A} : Finset K).card ≤ 2 := Finset.card_le_two
        omega
      rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨B, _, hB⟩
      exact ⟨B, fun h => hB (by simp [h]), fun h => hB (by simp [h])⟩
    rcases hexB with ⟨B, hB0, hBA⟩
    let Forb : Finset K :=
      {0, A, B, A + B, A * A / B, A * A / B + A, A * A / (A + B), A * B / (A + B)}
    have hForb_le : Forb.card ≤ 8 := card_insert8_le _ _ _ _ _ _ _ _
    have hexC : ∃ C : K, C ∉ Forb := by
      have hlt : Forb.card < (Finset.univ : Finset K).card := by
        rw [Finset.card_univ, hcardK]; omega
      rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨C, _, hC⟩
      exact ⟨C, hC⟩
    rcases hexC with ⟨C, hC⟩
    let D : K := B * C / A
    have hAD : A * D = B * C := mul_div_cancel₀ _ hA
    have hindK : LinearIndependent F ![A, B, C, D] := linIndep_four_of_avoid A B C hA hB0 hBA
      (fun h => hC (by simp [Forb, h])) (fun h => hC (by simp [Forb, h]))
      (fun h => hC (by simp [Forb, h])) (fun h => hC (by simp [Forb, h]))
      (fun h => hC (by simp [Forb, h])) (fun h => hC (by simp [Forb, h]))
      (fun h => hC (by simp [Forb, h])) (fun h => hC (by simp [Forb, h]))
    have hD0 : D ≠ 0 := by have := hindK.ne_zero (3 : Fin 4); simpa using this
    have hADne : A ≠ D := fun h => by
      have := hindK.injective (show ![A, B, C, D] 0 = ![A, B, C, D] 3 by simpa using h)
      exact absurd this (by decide)
    have hS := M_r4_props tr htr (by omega) A B C D hAD hindK
    have hT := M_c2_props tr htr hk3 A D hA hD0 hADne
    have hindF := linIndep_mulForm4 tr htr A B C D hindK
    let Ψ4 : K →ₗ[F] (Fin 4 → F) :=
      LinearMap.pi ![mulForm tr A, mulForm tr B, mulForm tr C, mulForm tr D]
    have hsurj4 := surj_of_linIndep_forms _ hindF
    have hfib := card_fiber_of_surj Ψ4 hsurj4 ![0, 1, 1, 0]
    have hfib_eq : (Finset.univ.filter (fun x : K => Ψ4 x = ![0, 1, 1, 0])).card = 2 ^ (k - 4) := by
      have h2k : 2 ^ k = 16 * 2 ^ (k - 4) := by
        have h16 : (16 : ℕ) = 2 ^ 4 := by decide
        rw [h16, ← pow_add]; congr 1; omega
      change 16 * _ = 2 ^ k at hfib; omega
    have hbij : (M_r4 tr A B C D \ M_c2 tr A D).card =
        (Finset.univ.filter (fun x : K => Ψ4 x = ![0, 1, 1, 0])).card := by
      refine Finset.card_bij (fun z _ => z⁻¹) ?_ ?_ ?_
      · intro z hz
        rcases Finset.mem_sdiff.mp hz with ⟨hzS, hzT⟩
        have hz0 : z ≠ 0 := (mem_Knz z).mp (Finset.mem_filter.mp hzS).1
        have hAD0 : mulForm tr A z⁻¹ = 0 ∧ mulForm tr D z⁻¹ = 0 := by
          by_contra hnot
          exact hzT (Finset.mem_filter.mpr ⟨(mem_Knz z).mpr hz0, by tauto⟩)
        have hQ := (Finset.mem_filter.mp hzS).2
        unfold Q4 at hQ
        rw [hAD0.1, hAD0.2] at hQ
        simp only [zero_add, zero_mul] at hQ
        have hBC1 : mulForm tr B z⁻¹ = 1 ∧ mulForm tr C z⁻¹ = 1 := by
          rcases zmod2_cases (mulForm tr B z⁻¹) with hb | hb <;>
          rcases zmod2_cases (mulForm tr C z⁻¹) with hc | hc
          · simp [hb, hc] at hQ
          · simp [hb, hc] at hQ
          · simp [hb, hc] at hQ
          · exact ⟨hb, hc⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        ext i; fin_cases i
        · exact hAD0.1
        · exact hBC1.1
        · exact hBC1.2
        · exact hAD0.2
      · intro z1 _ z2 _ hEq; exact inv_injective hEq
      · intro x hx
        have hΨ := (Finset.mem_filter.mp hx).2
        have hA0 : mulForm tr A x = 0 := congrFun hΨ 0
        have hB1 : mulForm tr B x = 1 := congrFun hΨ 1
        have hC1 : mulForm tr C x = 1 := congrFun hΨ 2
        have hD0' : mulForm tr D x = 0 := congrFun hΨ 3
        have hx0 : x ≠ 0 := fun h0 => by subst h0; simp [mulForm] at hB1
        refine ⟨x⁻¹, ?_, inv_inv x⟩
        rw [Finset.mem_sdiff, M_r4, M_c2, Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨(mem_Knz _).mpr (inv_ne_zero hx0), ?_⟩, ?_⟩
        · rw [inv_inv]; unfold Q4; rw [hA0, hB1, hC1, hD0']; decide
        · intro h; rw [inv_inv] at h
          rcases h.2 with h1 | h2
          · exact h1 hA0
          · exact h2 hD0'
    have hneST : M_r4 tr A B C D ≠ M_c2 tr A D := by
      intro hEq; rw [hEq, Finset.sdiff_self, Finset.card_empty] at hbij
      have hpos : 0 < 2 ^ (k - 4) := pow_pos (by omega) _
      omega
    exact ⟨M_r4 tr A B C D, hS.1, M_c2 tr A D, hT.1, hneST, by rw [hbij, hfib_eq]⟩

private lemma scaling_bound [Fintype K] (tr : K →ₗ[F] F) (htr : tr ≠ 0)
    (hk3 : 3 ≤ Module.finrank F K) (hkodd : Module.finrank F K % 2 = 1) (e : ℕ)
    (U : Finset K) (h0U : (0 : K) ∉ U)
    (hhit : ∀ S ∈ (MaxSet (K := K)), ∀ T ∈ (MaxSet (K := K)), S ≠ T → e + 1 ≤ (U ∩ (S \ T)).card) :
    (2 ^ Module.finrank F K - 1) * (e + 1) ≤ 2 ^ (Module.finrank F K - 4) * U.card := by
  set k := Module.finrank F K
  set delta := 2 ^ (k - 4)
  rcases closest_pair tr htr hk3 hkodd with ⟨S, hS, T, hT, hneST, hcardST⟩
  have hMS := (mem_MaxSet S).mp hS
  have hMT := (mem_MaxSet T).mp hT
  have hscale_hit : ∀ c ∈ (Knz (K := K)), e + 1 ≤ (U ∩ (S \ T).image (fun z => c * z)).card := by
    intro c hc
    have hc0 : c ≠ 0 := (mem_Knz c).mp hc
    have hSc : S.image (fun z => c * z) ∈ MaxSet := (mem_MaxSet _).mpr (Maximal_scale c hc0 S hMS)
    have hTc : T.image (fun z => c * z) ∈ MaxSet := (mem_MaxSet _).mpr (Maximal_scale c hc0 T hMT)
    have hne_c : S.image (fun z => c * z) ≠ T.image (fun z => c * z) := by
      intro hEq; apply hneST; ext z
      have hmem : c * z ∈ S.image (fun w => c * w) ↔ c * z ∈ T.image (fun w => c * w) := by rw [hEq]
      simp only [Finset.mem_image] at hmem
      constructor
      · intro hzS; rcases hmem.mp ⟨z, hzS, rfl⟩ with ⟨w, hwT, hcw⟩; exact (mul_left_cancel₀ hc0 hcw) ▸ hwT
      · intro hzT; rcases hmem.mpr ⟨z, hzT, rfl⟩ with ⟨w, hwS, hcw⟩; exact (mul_left_cancel₀ hc0 hcw) ▸ hwS
    have hdiff_eq : S.image (fun z => c * z) \ T.image (fun z => c * z) =
        (S \ T).image (fun z => c * z) := by
      ext w; simp only [Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨⟨z, hzS, rfl⟩, hnotT⟩; exact ⟨z, ⟨hzS, fun hzT => hnotT ⟨z, hzT, rfl⟩⟩, rfl⟩
      · rintro ⟨z, ⟨hzS, hzT⟩, rfl⟩; exact ⟨⟨z, hzS, rfl⟩, fun ⟨w, hwT, hcw⟩ => hzT ((mul_left_cancel₀ hc0 hcw) ▸ hwT)⟩
    rw [← hdiff_eq]
    exact hhit _ hSc _ hTc hne_c
  have hsum_le : (2 ^ k - 1) * (e + 1) ≤ ∑ c ∈ (Knz (K := K)), (U ∩ (S \ T).image (fun z => c * z)).card := by
    calc (2 ^ k - 1) * (e + 1) = ∑ _c ∈ (Knz (K := K)), (e + 1) := by rw [Finset.sum_const, smul_eq_mul, card_Knz]
      _ ≤ ∑ c ∈ (Knz (K := K)), (U ∩ (S \ T).image (fun z => c * z)).card := Finset.sum_le_sum hscale_hit
  have hsum_eq : ∑ c ∈ (Knz (K := K)), (U ∩ (S \ T).image (fun z => c * z)).card = delta * U.card := by
    have h1 : ∀ c ∈ (Knz (K := K)), (U ∩ (S \ T).image (fun z => c * z)).card =
        ∑ u ∈ U, if c⁻¹ * u ∈ S \ T then 1 else 0 := by
      intro c hc
      have hc0 : c ≠ 0 := (mem_Knz c).mp hc
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext u
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨huU, z, hzST, rfl⟩; exact ⟨huU, by rwa [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]⟩
      · rintro ⟨huU, hcu⟩; exact ⟨huU, c⁻¹ * u, hcu, by rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ u ∈ U, (∑ c ∈ (Knz (K := K)), if c⁻¹ * u ∈ S \ T then 1 else 0) = delta := by
      intro u huU
      have hu0 : u ≠ 0 := fun h0 => h0U (h0 ▸ huU)
      have hcardST' : (S \ T).card = delta := hcardST
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, ← hcardST']
      refine Finset.card_bij (fun c _ => c⁻¹ * u) ?_ ?_ ?_
      · intro c hc; exact (Finset.mem_filter.mp hc).2
      · intro c1 _ c2 _ hEq; exact inv_injective (mul_right_cancel₀ hu0 hEq)
      · intro z hzST
        have hz0 : z ≠ 0 := fun h0 => hMS.1.1 (h0 ▸ (Finset.mem_sdiff.mp hzST).1)
        refine ⟨u * z⁻¹, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨(mem_Knz _).mpr (mul_ne_zero hu0 (inv_ne_zero hz0)), ?_⟩
          have hmul : (u * z⁻¹)⁻¹ * u = z := by
            calc (u * z⁻¹)⁻¹ * u = z * (u⁻¹ * u) := by rw [mul_inv, inv_inv]; ring
              _ = z := by rw [inv_mul_cancel₀ hu0, mul_one]
          rwa [hmul]
        · calc (u * z⁻¹)⁻¹ * u = z * (u⁻¹ * u) := by rw [mul_inv, inv_inv]; ring
            _ = z := by rw [inv_mul_cancel₀ hu0, mul_one]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private lemma M_c2_fiber_le [Fintype K] (tr : K →ₗ[F] F) (htr : tr ≠ 0)
    (A B : K) (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A ≠ B) :
    ((Finset.univ.filter (fun p : K × K => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2)).filter
      (fun p => M_c2 tr p.1 p.2 = M_c2 tr A B)).card ≤ 6 := by
  have htr_bij := mulForm_bijective tr htr
  have hind : LinearIndependent F ![mulForm tr A, mulForm tr B] := by
    rw [Fintype.linearIndependent_iff]; intro c hsum
    rw [Fin.sum_univ_two] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    have hlin : mulForm tr (c 0 • A + c 1 • B) = 0 := by
      ext x; have hx := LinearMap.congr_fun hsum x
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply] at hx
      simpa [mulForm, add_mul, smul_mul_assoc, map_add, map_smul] using hx
    have h0 : c 0 • A + c 1 • B = 0 := htr_bij.1 (by rw [hlin]; ext x; simp [mulForm])
    rcases zmod2_cases (c 0) with h0c | h0c <;> rcases zmod2_cases (c 1) with h1c | h1c
    · intro i; fin_cases i <;> assumption
    · simp [h0c, h1c] at h0; exact (hB h0).elim
    · simp [h0c, h1c] at h0; exact (hA h0).elim
    · simp [h0c, h1c] at h0
      exact (hAB (by calc A = (A + B) + B := by rw [add_assoc, char2_add_self, add_zero]
                          _ = B := by rw [h0, zero_add])).elim
  have hsurj := surj_of_linIndep_forms ![mulForm tr A, mulForm tr B] hind
  rcases hsurj ![1, 0] with ⟨e1, he1⟩
  rcases hsurj ![0, 1] with ⟨e2, he2⟩
  have hAe1 : mulForm tr A e1 = 1 := congrFun he1 0
  have hBe1 : mulForm tr B e1 = 0 := congrFun he1 1
  have hAe2 : mulForm tr A e2 = 0 := congrFun he2 0
  have hBe2 : mulForm tr B e2 = 1 := congrFun he2 1
  let C3 : Finset K := {A, B, A + B}
  let C6 : Finset (K × K) := (C3 ×ˢ C3).filter (fun p => p.1 ≠ p.2)
  have hC6_le : C6.card ≤ 6 := by
    have hC3_le : C3.card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)
    have hdiag : (C3.image (fun x => (x, x))) ⊆ C3 ×ˢ C3 := by
      intro p hp; rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩; exact Finset.mem_product.mpr ⟨hx, hx⟩
    have hdisj : Disjoint C6 (C3.image (fun x => (x, x))) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_image.mp hp2 with ⟨x, _, rfl⟩
      exact (Finset.mem_filter.mp hp1).2 rfl
    have hsum := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (fun p : K × K => p.1 ≠ p.2) (C3 ×ˢ C3)) hdiag)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_product,
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)] at hsum
    have : C3.card = 0 ∨ C3.card = 1 ∨ C3.card = 2 ∨ C3.card = 3 := by omega
    rcases this with h | h | h | h <;> (rw [h] at hsum; omega)
  refine le_trans (Finset.card_le_card ?_) hC6_le
  intro ⟨A', B'⟩ hmem
  rcases Finset.mem_filter.mp hmem with ⟨hGP, hMeq⟩
  rcases (Finset.mem_filter.mp hGP).2 with ⟨hA', hB', hne'⟩
  have hvan : ∀ x : K, mulForm tr A x = 0 → mulForm tr B x = 0 →
      mulForm tr A' x = 0 ∧ mulForm tr B' x = 0 := by
    intro x hxA hxB
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hnot : x⁻¹ ∉ M_c2 tr A B := by simp [M_c2, hxA, hxB]
      rw [← hMeq] at hnot
      have hmemKnz : x⁻¹ ∈ (Knz (K := K)) := (mem_Knz _).mpr (inv_ne_zero hx0)
      by_contra hnot'
      exact hnot (Finset.mem_filter.mpr ⟨hmemKnz, by rw [inv_inv]; tauto⟩)
  have hlin_in : ∀ R : K, R ≠ 0 →
      (∀ x : K, mulForm tr A x = 0 → mulForm tr B x = 0 → mulForm tr R x = 0) → R ∈ C3 := by
    intro R hR0 hRv
    have hdecomp : ∀ x : K,
        mulForm tr R x = (mulForm tr R e1) * (mulForm tr A x) + (mulForm tr R e2) * (mulForm tr B x) := by
      intro x
      let y := x - (mulForm tr A x) • e1 - (mulForm tr B x) • e2
      have hyA : mulForm tr A y = 0 := by simp [y, map_sub, map_smul, hAe1, hAe2]
      have hyB : mulForm tr B y = 0 := by simp [y, map_sub, map_smul, hBe1, hBe2]
      have hyR := hRv y hyA hyB
      simp only [y, map_sub, map_smul, smul_eq_mul] at hyR
      calc mulForm tr R x
          = (mulForm tr R x - mulForm tr A x * mulForm tr R e1 - mulForm tr B x * mulForm tr R e2) +
            (mulForm tr R e1 * mulForm tr A x + mulForm tr R e2 * mulForm tr B x) := by ring
        _ = mulForm tr R e1 * mulForm tr A x + mulForm tr R e2 * mulForm tr B x := by
            rw [hyR, zero_add]
    have hReq : R = (mulForm tr R e1) • A + (mulForm tr R e2) • B := by
      apply htr_bij.1; ext x; rw [hdecomp x]
      simp [mulForm, add_mul, smul_mul_assoc, map_add, map_smul]
    rcases zmod2_cases (mulForm tr R e1) with h1 | h1 <;>
    rcases zmod2_cases (mulForm tr R e2) with h2 | h2
    · rw [h1, h2] at hReq; simp at hReq; exact (hR0 hReq).elim
    · rw [h1, h2] at hReq; simp [C3, hReq]
    · rw [h1, h2] at hReq; simp [C3, hReq]
    · rw [h1, h2] at hReq; simp [C3, hReq]
  rw [Finset.mem_filter, Finset.mem_product]
  exact ⟨⟨hlin_in A' hA' (fun x hxA hxB => (hvan x hxA hxB).1),
          hlin_in B' hB' (fun x hxA hxB => (hvan x hxA hxB).2)⟩, hne'⟩

private lemma M_r4_fiber_le [Fintype K] (tr : K →ₗ[F] F) (htr : tr ≠ 0)
    (A B C : K) (hA : A ≠ 0) (hindK : LinearIndependent F ![A, B, C, B * C / A])
    [DecidablePred (fun t : K × K × K => t.1 ≠ 0 ∧
        LinearIndependent F ![t.1, t.2.1, t.2.2, t.2.1 * t.2.2 / t.1])] :
    ((Finset.univ.filter (fun t : K × K × K => t.1 ≠ 0 ∧
        LinearIndependent F ![t.1, t.2.1, t.2.2, t.2.1 * t.2.2 / t.1])).filter
      (fun t => M_r4 tr t.1 t.2.1 t.2.2 (t.2.1 * t.2.2 / t.1) = M_r4 tr A B C (B * C / A))).card ≤ 12 := by
  have htr_bij := mulForm_bijective tr htr
  let D : K := B * C / A
  have hAD : A * D = B * C := mul_div_cancel₀ _ hA
  have hindF := linIndep_mulForm4 tr htr A B C D hindK
  let Ψ : K →ₗ[F] (Fin 4 → F) :=
    LinearMap.pi ![mulForm tr A, mulForm tr B, mulForm tr C, mulForm tr D]
  have hsurj := surj_of_linIndep_forms _ hindF
  rcases hsurj ![1, 0, 0, 0] with ⟨v0, hv0⟩
  rcases hsurj ![0, 1, 0, 0] with ⟨v1, hv1⟩
  rcases hsurj ![0, 0, 1, 0] with ⟨v2, hv2⟩
  rcases hsurj ![0, 0, 0, 1] with ⟨v3, hv3⟩
  let vs : Fin 4 → K := ![v0, v1, v2, v3]
  have hΨvs : ∀ i j : Fin 4, Ψ (vs i) j = if i = j then 1 else 0 := by
    have hv0' : Ψ v0 = ![1, 0, 0, 0] := hv0
    have hv1' : Ψ v1 = ![0, 1, 0, 0] := hv1
    have hv2' : Ψ v2 = ![0, 0, 1, 0] := hv2
    have hv3' : Ψ v3 = ![0, 0, 0, 1] := hv3
    intro i j
    fin_cases i
    · change Ψ v0 j = _; rw [hv0']; fin_cases j <;> decide
    · change Ψ v1 j = _; rw [hv1']; fin_cases j <;> decide
    · change Ψ v2 j = _; rw [hv2']; fin_cases j <;> decide
    · change Ψ v3 j = _; rw [hv3']; fin_cases j <;> decide
  let C12 : Finset (K × K × K) :=
    list12.toFinset.image (fun t => (evalMask A B C D t.1, evalMask A B C D t.2.1, evalMask A B C D t.2.2.1))
  have hC12_le : C12.card ≤ 12 := by
    calc C12.card ≤ list12.toFinset.card := Finset.card_image_le
      _ ≤ list12.length := List.toFinset_card_le list12
      _ = 12 := rfl
  refine le_trans (Finset.card_le_card ?_) hC12_le
  intro ⟨A', B', C'⟩ hmem
  rcases Finset.mem_filter.mp hmem with ⟨hGT', hMeq⟩
  rcases (Finset.mem_filter.mp hGT').2 with ⟨hA', hindK'⟩
  let D' : K := B' * C' / A'
  have hAD' : A' * D' = B' * C' := mul_div_cancel₀ _ hA'
  have hindF' := linIndep_mulForm4 tr htr A' B' C' D' hindK'
  let Ψ' : K →ₗ[F] (Fin 4 → F) :=
    LinearMap.pi ![mulForm tr A', mulForm tr B', mulForm tr C', mulForm tr D']
  have hsurj' := surj_of_linIndep_forms _ hindF'
  have hQeq : ∀ x : K, q0F (Ψ' x) = q0F (Ψ x) := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0; simp [q0F]
    · have hiff : x⁻¹ ∈ M_r4 tr A' B' C' D' ↔ x⁻¹ ∈ M_r4 tr A B C D := by rw [hMeq]
      have hxinv : x⁻¹ ≠ 0 := inv_ne_zero hx0
      simp only [M_r4, Finset.mem_filter, mem_Knz, inv_inv] at hiff
      have hiff' : q0F (Ψ' x) ≠ 0 ↔ q0F (Ψ x) ≠ 0 := by
        constructor
        · intro h; exact (hiff.mp ⟨hxinv, h⟩).2
        · intro h; exact (hiff.mpr ⟨hxinv, h⟩).2
      rcases zmod2_cases (q0F (Ψ' x)) with h1 | h1 <;> rcases zmod2_cases (q0F (Ψ x)) with h2 | h2
      · rw [h1, h2]
      · exfalso; exact (hiff'.mpr (by rw [h2]; decide)) h1
      · exfalso; exact (hiff'.mp (by rw [h1]; decide)) h2
      · rw [h1, h2]
  have hker_sub : LinearMap.ker Ψ' ≤ LinearMap.ker Ψ := by
    intro y hy
    rw [LinearMap.mem_ker] at hy ⊢
    have hB0 : ∀ x : K, q0F (Ψ (x + y)) + q0F (Ψ x) + q0F (Ψ y) = 0 := by
      intro x
      rw [← hQeq (x + y), ← hQeq x, ← hQeq y, map_add, hy, add_zero]
      simp [q0F, zmod2_add_self]
    have hpol : ∀ x : K,
        Ψ x 0 * Ψ y 3 + Ψ x 3 * Ψ y 0 + Ψ x 1 * Ψ y 2 + Ψ x 2 * Ψ y 1 = 0 := by
      intro x
      have h := hB0 x
      simp only [q0F, map_add, Pi.add_apply] at h
      have h2 : (2 : F) = 0 := by decide
      have hr : (Ψ x 0 + Ψ y 0 + (Ψ x 3 + Ψ y 3) + (Ψ x 0 + Ψ y 0) * (Ψ x 3 + Ψ y 3) +
                 (Ψ x 1 + Ψ y 1) * (Ψ x 2 + Ψ y 2)) +
                (Ψ x 0 + Ψ x 3 + Ψ x 0 * Ψ x 3 + Ψ x 1 * Ψ x 2) +
                (Ψ y 0 + Ψ y 3 + Ψ y 0 * Ψ y 3 + Ψ y 1 * Ψ y 2) =
                (Ψ x 0 * Ψ y 3 + Ψ x 3 * Ψ y 0 + Ψ x 1 * Ψ y 2 + Ψ x 2 * Ψ y 1) +
                (2 : F) * (Ψ x 0 + Ψ y 0 + Ψ x 3 + Ψ y 3 + Ψ x 0 * Ψ x 3 + Ψ y 0 * Ψ y 3 +
                           Ψ x 1 * Ψ x 2 + Ψ y 1 * Ψ y 2) := by ring
      rw [hr, h2, zero_mul, add_zero] at h
      exact h
    ext j
    fin_cases j
    · have h := hpol (vs 3); simp [hΨvs] at h; exact h
    · have h := hpol (vs 2); simp [hΨvs] at h; exact h
    · have h := hpol (vs 1); simp [hΨvs] at h; exact h
    · have h := hpol (vs 0); simp [hΨvs] at h; exact h
  have hker_eq : LinearMap.ker Ψ' = LinearMap.ker Ψ := by
    have hfin1 := LinearMap.finrank_range_add_finrank_ker Ψ
    have hfin2 := LinearMap.finrank_range_add_finrank_ker Ψ'
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hfin1
    rw [LinearMap.range_eq_top.mpr hsurj', finrank_top] at hfin2
    exact Submodule.eq_of_le_of_finrank_eq hker_sub (by omega)
  have hmask_of : ∀ R : K, (∀ y ∈ LinearMap.ker Ψ, mulForm tr R y = 0) →
      let m : Fin 16 := e16 (fun i => mulForm tr R (vs i))
      R = evalMask A B C D m ∧
      ∀ x : Fin 16, (mulForm tr R (∑ i : Fin 4, (e16.symm x i) • vs i) = 1) ↔ dot16 m x = true := by
    intro R hRv
    let m : Fin 16 := e16 (fun i => mulForm tr R (vs i))
    have hdecomp : ∀ x : K, mulForm tr R x =
        ∑ i : Fin 4, (mulForm tr R (vs i)) * (Ψ x i) := by
      intro x
      let y := x - ∑ i : Fin 4, (Ψ x i) • vs i
      have hy : y ∈ LinearMap.ker Ψ := by
        rw [LinearMap.mem_ker]; ext j
        simp only [y, map_sub, map_sum, map_smul, Pi.sub_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hΨvs]
        simp
      have hyR := hRv y hy
      simp only [y, map_sub, map_sum, map_smul, smul_eq_mul] at hyR
      rw [sub_eq_zero.mp hyR]
      refine Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    have hReq : R = evalMask A B C D m := by
      apply htr_bij.1; ext x; rw [hdecomp x]; unfold evalMask
      have hmul_bK : ∀ (b : Bool) (X : K), mulForm tr (bK b * X) x =
          (if b then 1 else 0) * mulForm tr X x := by
        intro b X; cases b <;> simp [bK, mulForm]
      have hadd_m : ∀ (X Y : K), mulForm tr (X + Y) x = mulForm tr X x + mulForm tr Y x := by
        intro X Y; simp [mulForm, add_mul]
      rw [hadd_m, hadd_m, hadd_m, hmul_bK, hmul_bK, hmul_bK, hmul_bK, Fin.sum_univ_four]
      have hci : ∀ i : Fin 4, (if bt16 m i.val then (1 : F) else 0) = mulForm tr R (vs i) := fun i =>
        congrFun (e16.symm_apply_apply (fun j => mulForm tr R (vs j))) i
      have hci0 : (if bt16 m 0 then (1 : F) else 0) = mulForm tr R (vs 0) := hci 0
      have hci1 : (if bt16 m 1 then (1 : F) else 0) = mulForm tr R (vs 1) := hci 1
      have hci2 : (if bt16 m 2 then (1 : F) else 0) = mulForm tr R (vs 2) := hci 2
      have hci3 : (if bt16 m 3 then (1 : F) else 0) = mulForm tr R (vs 3) := hci 3
      rw [hci0, hci1, hci2, hci3]; rfl
    refine ⟨hReq, fun x => ?_⟩
    rw [map_sum]; simp only [map_smul, smul_eq_mul]
    have hci : ∀ i : Fin 4, mulForm tr R (vs i) = e16.symm m i := fun i =>
      (congrFun (e16.symm_apply_apply (fun j => mulForm tr R (vs j))) i).symm
    simp_rw [hci]
    rw [show (e16 fun i => e16.symm m i) = m from e16.apply_symm_apply m]
    have hdot1 : ∀ (a b : Fin 16),
        (∑ i : Fin 4, (e16.symm b i) * (e16.symm a i) = 1) ↔ dot16 a b = true := by
      intro a b; fin_cases a <;> fin_cases b <;> decide
    exact hdot1 m x
  have hvan : ∀ i : Fin 4, ∀ y ∈ LinearMap.ker Ψ,
      ![mulForm tr A', mulForm tr B', mulForm tr C', mulForm tr D'] i y = 0 := by
    intro i y hy; rw [← hker_eq, LinearMap.mem_ker] at hy; exact congrFun hy i
  rcases hmask_of A' (hvan 0) with ⟨hA'm, hA'd⟩
  rcases hmask_of B' (hvan 1) with ⟨hB'm, hB'd⟩
  rcases hmask_of C' (hvan 2) with ⟨hC'm, hC'd⟩
  rcases hmask_of D' (hvan 3) with ⟨hD'm, hD'd⟩
  let ma := e16 (fun i => mulForm tr A' (vs i))
  let mb := e16 (fun i => mulForm tr B' (vs i))
  let mc := e16 (fun i => mulForm tr C' (vs i))
  let md := e16 (fun i => mulForm tr D' (vs i))
  have hall_q : ∀ x : Fin 16, q4b ma mb mc md x = q0b x := by
    intro x
    let vx : K := ∑ i : Fin 4, (e16.symm x i) • vs i
    have hΨvx : Ψ vx = e16.symm x := by
      ext j; simp only [vx, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hΨvs]; simp
    have hval : ∀ (m : Fin 16) (R : K), ((mulForm tr R vx = 1) ↔ dot16 m x = true) →
        mulForm tr R vx = if dot16 m x then 1 else 0 := by
      intro m R hiff
      rcases zmod2_cases (mulForm tr R vx) with h0 | h1
      · rw [h0]; cases hdm : dot16 m x
        · rfl
        · exact absurd (hiff.mpr hdm) (by rw [h0]; decide)
      · rw [h1, hiff.mp h1]; rfl
    have ha_v := hval ma A' (hA'd x)
    have hb_v := hval mb B' (hB'd x)
    have hc_v := hval mc C' (hC'd x)
    have hd_v := hval md D' (hD'd x)
    have hqe := hQeq vx; rw [hΨvx] at hqe
    have hqb_r : q0F (e16.symm x) = if q0b x then 1 else 0 := by
      have := q0F_iff_q0b (e16.symm x); rw [e16.apply_symm_apply] at this
      cases hqbx : q0b x
      · simp [this.mpr hqbx]
      · rcases zmod2_cases (q0F (e16.symm x)) with h0 | h1
        · rw [this.mp h0] at hqbx; exact absurd hqbx (by decide)
        · simp [h1]
    have hqb_l : q0F (Ψ' vx) = if q4b ma mb mc md x then 1 else 0 := by
      change mulForm tr A' vx + mulForm tr D' vx + mulForm tr A' vx * mulForm tr D' vx +
             mulForm tr B' vx * mulForm tr C' vx = _
      rw [ha_v, hb_v, hc_v, hd_v]; unfold q4b
      cases dot16 ma x <;> cases dot16 mb x <;> cases dot16 mc x <;> cases dot16 md x <;> decide
    rw [hqb_l, hqb_r] at hqe
    cases h1 : q4b ma mb mc md x <;> cases h2 : q0b x <;> simp [h1, h2] at hqe ⊢
  change A' = evalMask A B C D ma at hA'm
  change B' = evalMask A B C D mb at hB'm
  change C' = evalMask A B C D mc at hC'm
  change D' = evalMask A B C D md at hD'm
  have hmb0 : mb ≠ 0 := fun h0 => by
    have hB'0 : B' = 0 := by rw [hB'm, h0]; simp [evalMask, bK, bt16]
    exact hindK'.ne_zero 1 (by simpa using hB'0)
  have hmc0 : mc ≠ 0 := fun h0 => by
    have hC'0 : C' = 0 := by rw [hC'm, h0]; simp [evalMask, bK, bt16]
    exact hindK'.ne_zero 2 (by simpa using hC'0)
  have hmbc : mb ≠ mc := fun hEq => by
    have hBC : B' = C' := by rw [hB'm, hC'm, hEq]
    exact absurd (hindK'.injective (show ![A', B', C', D'] 1 = ![A', B', C', D'] 2 by simpa using hBC)) (by decide)
  have hsf_eq : sf16 ma md = (List.finRange 16).filter (fun x => dot16 mb x && dot16 mc x) := by
    unfold sf16; refine List.filter_congr (fun x _ => ?_)
    have hqx := hall_q x; unfold q4b at hqx; rw [← hqx]
    cases dot16 ma x <;> cases dot16 mb x <;> cases dot16 mc x <;> cases dot16 md x <;> decide
  have hsf_len : (sf16 ma md).length = 4 := by rw [hsf_eq]; exact bc_sf_len4 mb mc hmb0 hmc0 hmbc
  have hmb_cand : mb ∈ cand16 ma md := by
    rw [cand16, List.mem_filter]; refine ⟨List.mem_finRange mb, ?_⟩
    rw [List.all_eq_true]; intro x hx; rw [hsf_eq, List.mem_filter] at hx
    exact (Bool.and_eq_true _ _ |>.mp hx.2).1
  have hmc_cand : mc ∈ cand16 ma md := by
    rw [cand16, List.mem_filter]; refine ⟨List.mem_finRange mc, ?_⟩
    rw [List.all_eq_true]; intro x hx; rw [hsf_eq, List.mem_filter] at hx
    exact (Bool.and_eq_true _ _ |>.mp hx.2).2
  have hall_b : (List.finRange 16).all (fun x => q4b ma mb mc md x == q0b x) = true := by
    rw [List.all_eq_true]; intro x _; simp [hall_q x]
  rcases sym12_decide ma md hsf_len mb hmb_cand mc hmc_cand hall_b with ⟨hcross, hmem12⟩
  have hsq0 := evalMask_prod_eq_sq A B C D hAD ma mb mc md hcross
  rw [← hA'm, ← hB'm, ← hC'm, ← hD'm, hAD', char2_add_self] at hsq0
  have hlin0 : bK (sqBit ma mb mc md 0) * A + bK (sqBit ma mb mc md 1) * B +
      bK (sqBit ma mb mc md 2) * C + bK (sqBit ma mb mc md 3) * D = 0 := by
    rcases mul_eq_zero.mp hsq0.symm with h | h <;> exact h
  have hsq_false : ∀ i : Fin 4, sqBit ma mb mc md i.val = false := by
    let cs : Fin 4 → F := fun i => if sqBit ma mb mc md i.val then 1 else 0
    have hsum_cs : ∑ i : Fin 4, cs i • ![A, B, C, D] i = 0 := by
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hconv : ∀ (b : Bool) (X : K), (if b then (1 : F) else 0) • X = bK b * X := by
        intro b X; cases b <;> simp [bK]
      simpa [cs, hconv] using hlin0
    rw [Fintype.linearIndependent_iff] at hindK
    have hcs0 := hindK cs hsum_cs
    intro i; have hi := hcs0 i; dsimp only [cs] at hi
    cases hb : sqBit ma mb mc md i.val
    · rfl
    · rw [hb] at hi; exact absurd hi (by decide)
  have hin12 : (ma, mb, mc, md) ∈ list12 :=
    hmem12 (hsq_false 0) (hsq_false 1) (hsq_false 2) (hsq_false 3)
  rw [Finset.mem_image]
  exact ⟨(ma, mb, mc, md), List.mem_toFinset.mpr hin12, by rw [← hA'm, ← hB'm, ← hC'm]⟩

private lemma MaxSet_card_ge [Fintype K] (tr : K →ₗ[F] F) (htr : tr ≠ 0)
    (hk3 : 3 ≤ Module.finrank F K) :
    (2 ^ Module.finrank F K - 1) * (2 ^ Module.finrank F K - 2) * (2 ^ Module.finrank F K - 6) ≤
      12 * (MaxSet (K := K)).card := by
  classical
  set k := Module.finrank F K
  let : Fintype (K →ₗ[F] F) := Fintype.ofEquiv _ (dualEquivFun K).symm
  have hcardK : Fintype.card K = 2 ^ k := (dual_card_eq (K := K)).1
  let GoodPairs : Finset (K × K) :=
    Finset.univ.filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2)
  have hGP_card : GoodPairs.card = (2 ^ k - 1) * (2 ^ k - 2) := by
    have hbiU : GoodPairs = (Knz (K := K)).biUnion (fun A => ((Knz (K := K)).erase A).image (fun B => (A, B))) := by
      ext ⟨A, B⟩
      simp only [GoodPairs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, mem_Knz, Prod.mk.injEq]
      constructor
      · rintro ⟨hA, hB, hAB⟩; exact ⟨A, hA, B, ⟨hAB.symm, hB⟩, rfl, rfl⟩
      · rintro ⟨A', hA', B', ⟨hBA, hB'⟩, rfl, rfl⟩; exact ⟨hA', hB', hBA.symm⟩
    rw [hbiU, Finset.card_biUnion]
    · have hterm : ∀ A ∈ (Knz (K := K)), (((Knz (K := K)).erase A).image (fun B => (A, B))).card = 2 ^ k - 2 := by
        intro A hA
        have hc : (Knz (K := K)).card = 2 ^ k - 1 := card_Knz (K := K)
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            Finset.card_erase_of_mem hA, hc]
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_Knz]
    · intro A1 _ A2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  let M1 : Finset (Finset K) := GoodPairs.image (fun p => M_c2 tr p.1 p.2)
  have hM1_sub : M1 ⊆ MaxSet := by
    intro S hS; rcases Finset.mem_image.mp hS with ⟨⟨A, B⟩, hAB, rfl⟩
    rcases (Finset.mem_filter.mp hAB).2 with ⟨hA, hB, hne⟩
    exact (M_c2_props tr htr hk3 A B hA hB hne).1
  have hM1_lb : (2 ^ k - 1) * (2 ^ k - 2) ≤ 6 * M1.card := by
    have hsum : GoodPairs.card = ∑ S ∈ M1, (GoodPairs.filter (fun p => M_c2 tr p.1 p.2 = S)).card := by
      have hbiU : GoodPairs = M1.biUnion (fun S => GoodPairs.filter (fun p => M_c2 tr p.1 p.2 = S)) := by
        ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hp; exact ⟨M_c2 tr p.1 p.2, Finset.mem_image_of_mem _ hp, hp, rfl⟩
        · rintro ⟨_, _, hp, _⟩; exact hp
      conv_lhs => rw [hbiU]
      rw [Finset.card_biUnion]
      intro S1 _ S2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← hGP_card, hsum]
    calc ∑ S ∈ M1, (GoodPairs.filter (fun p => M_c2 tr p.1 p.2 = S)).card
        ≤ ∑ _S ∈ M1, 6 := by
            refine Finset.sum_le_sum (fun S hS => ?_)
            rcases Finset.mem_image.mp hS with ⟨⟨A, B⟩, hAB, rfl⟩
            rcases (Finset.mem_filter.mp hAB).2 with ⟨hA, hB, hne⟩
            exact M_c2_fiber_le tr htr A B hA hB hne
      _ = 6 * M1.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  by_cases hk3eq : k = 3
  · have h8 : 2 ^ k = 8 := by rw [hk3eq]; decide
    have hle : M1.card ≤ (MaxSet (K := K)).card := Finset.card_le_card hM1_sub
    rw [h8] at hM1_lb ⊢; omega
  · have hk4 : 4 ≤ k := by omega
    let GoodTriples : Finset (K × K × K) :=
      Finset.univ.filter (fun t => t.1 ≠ 0 ∧ LinearIndependent F ![t.1, t.2.1, t.2.2, t.2.1 * t.2.2 / t.1])
    have hGT_lb : (2 ^ k - 1) * (2 ^ k - 2) * (2 ^ k - 8) ≤ GoodTriples.card := by
      let Forb : K → K → Finset K := fun A B =>
        {0, A, B, A + B, A * A / B, A * A / B + A, A * A / (A + B), A * B / (A + B)}
      let Sub : Finset (K × K × K) :=
        GoodPairs.biUnion (fun p => (Finset.univ \ Forb p.1 p.2).image (fun C => (p.1, p.2, C)))
      have hSub_in : Sub ⊆ GoodTriples := by
        intro ⟨A, B, C⟩ hmem
        rcases Finset.mem_biUnion.mp hmem with ⟨⟨A', B'⟩, hGP, hCim⟩
        rcases Finset.mem_image.mp hCim with ⟨C', hC', hEq⟩
        obtain ⟨hAeq, hBeq, hCeq⟩ : A' = A ∧ B' = B ∧ C' = C := by simpa using hEq
        subst hAeq hBeq hCeq
        rcases (Finset.mem_filter.mp hGP).2 with ⟨hA, hB0, hBA⟩
        have hC : C' ∉ Forb A' B' := (Finset.mem_sdiff.mp hC').2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hA, linIndep_four_of_avoid A' B' C' hA hB0 hBA.symm
          (fun h => hC (by simp [Forb, h])) (fun h => hC (by simp [Forb, h]))
          (fun h => hC (by simp [Forb, h])) (fun h => hC (by simp [Forb, h]))
          (fun h => hC (by simp [Forb, h])) (fun h => hC (by simp [Forb, h]))
          (fun h => hC (by simp [Forb, h])) (fun h => hC (by simp [Forb, h]))⟩
      have hSub_card : (2 ^ k - 1) * (2 ^ k - 2) * (2 ^ k - 8) ≤ Sub.card := by
        rw [Finset.card_biUnion]
        · calc (2 ^ k - 1) * (2 ^ k - 2) * (2 ^ k - 8)
              = ∑ _p ∈ GoodPairs, (2 ^ k - 8) := by rw [Finset.sum_const, smul_eq_mul, hGP_card]
            _ ≤ ∑ p ∈ GoodPairs, ((Finset.univ \ Forb p.1 p.2).image (fun C => (p.1, p.2, C))).card := by
                  refine Finset.sum_le_sum (fun p _ => ?_)
                  rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2),
                      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcardK]
                  have hFle : (Forb p.1 p.2).card ≤ 8 := card_insert8_le _ _ _ _ _ _ _ _
                  omega
        · intro p1 _ p2 _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro t ht1 ht2
          rcases Finset.mem_image.mp ht1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp ht2 with ⟨_, _, hEq⟩
          exact hne (Prod.ext (Prod.mk.inj hEq).1.symm (Prod.mk.inj (Prod.mk.inj hEq).2).1.symm)
      exact le_trans hSub_card (Finset.card_le_card hSub_in)
    let M2 : Finset (Finset K) := GoodTriples.image (fun t => M_r4 tr t.1 t.2.1 t.2.2 (t.2.1 * t.2.2 / t.1))
    have hM2_sub : M2 ⊆ MaxSet := by
      intro S hS; rcases Finset.mem_image.mp hS with ⟨⟨A, B, C⟩, hGT, rfl⟩
      rcases (Finset.mem_filter.mp hGT).2 with ⟨hA, hind⟩
      exact (M_r4_props tr htr hk4 A B C (B * C / A) (mul_div_cancel₀ _ hA) hind).1
    have hM12_disj : Disjoint M1 M2 := by
      rw [Finset.disjoint_left]; intro S hS1 hS2
      rcases Finset.mem_image.mp hS1 with ⟨⟨A, B⟩, hGP, rfl⟩
      rcases (Finset.mem_filter.mp hGP).2 with ⟨hA, hB, hAB⟩
      rcases Finset.mem_image.mp hS2 with ⟨⟨A', B', C'⟩, hGT, hEq⟩
      rcases (Finset.mem_filter.mp hGT).2 with ⟨hA', hind'⟩
      have hc1 : (M_c2 tr A B).card = 3 * 2 ^ (k - 2) := (M_c2_props tr htr hk3 A B hA hB hAB).2
      have hc2 : (M_r4 tr A' B' C' (B' * C' / A')).card = 10 * 2 ^ (k - 4) :=
        (M_r4_props tr htr hk4 A' B' C' (B' * C' / A') (mul_div_cancel₀ _ hA') hind').2
      rw [hEq] at hc2
      have hpow : 2 ^ (k - 2) = 4 * 2 ^ (k - 4) := by
        have h4 : (4 : ℕ) = 2 ^ 2 := by decide
        rw [h4, ← pow_add]; congr 1; omega
      have h12 : 12 * 2 ^ (k - 4) = 10 * 2 ^ (k - 4) := by
        calc 12 * 2 ^ (k - 4) = 3 * (4 * 2 ^ (k - 4)) := by ring
          _ = 3 * 2 ^ (k - 2) := by rw [← hpow]
          _ = (M_c2 tr A B).card := hc1.symm
          _ = 10 * 2 ^ (k - 4) := hc2
      have hpos : 0 < 2 ^ (k - 4) := pow_pos (by omega) _
      omega
    have hM2_lb : (2 ^ k - 1) * (2 ^ k - 2) * (2 ^ k - 8) ≤ 12 * M2.card := by
      have hsum : GoodTriples.card =
          ∑ S ∈ M2, (GoodTriples.filter (fun t => M_r4 tr t.1 t.2.1 t.2.2 (t.2.1 * t.2.2 / t.1) = S)).card := by
        have hbiU : GoodTriples =
            M2.biUnion (fun S => GoodTriples.filter (fun t => M_r4 tr t.1 t.2.1 t.2.2 (t.2.1 * t.2.2 / t.1) = S)) := by
          ext t; simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · intro ht; exact ⟨M_r4 tr t.1 t.2.1 t.2.2 (t.2.1 * t.2.2 / t.1), Finset.mem_image_of_mem _ ht, ht, rfl⟩
          · rintro ⟨_, _, ht, _⟩; exact ht
        conv_lhs => rw [hbiU]
        rw [Finset.card_biUnion]
        intro S1 _ S2 _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro t h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      calc (2 ^ k - 1) * (2 ^ k - 2) * (2 ^ k - 8)
          ≤ GoodTriples.card := hGT_lb
        _ = ∑ S ∈ M2, (GoodTriples.filter (fun t => M_r4 tr t.1 t.2.1 t.2.2 (t.2.1 * t.2.2 / t.1) = S)).card := hsum
        _ ≤ ∑ _S ∈ M2, 12 := by
            refine Finset.sum_le_sum (fun S hS => ?_)
            rcases Finset.mem_image.mp hS with ⟨⟨A, B, C⟩, hGT, rfl⟩
            rcases (Finset.mem_filter.mp hGT).2 with ⟨hA, hind⟩
            exact M_r4_fiber_le tr htr A B C hA hind
        _ = 12 * M2.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h12sum : M1.card + M2.card ≤ (MaxSet (K := K)).card := by
      rw [← Finset.card_union_of_disjoint hM12_disj]
      exact Finset.card_le_card (Finset.union_subset hM1_sub hM2_sub)
    have h2k_ge8 : 8 ≤ 2 ^ k := le_trans (by decide : 8 = 2 ^ 3).le (Nat.pow_le_pow_right (by omega) hk3)
    have halg : (2 ^ k - 1) * (2 ^ k - 2) * (2 ^ k - 6) =
        2 * ((2 ^ k - 1) * (2 ^ k - 2)) + (2 ^ k - 1) * (2 ^ k - 2) * (2 ^ k - 8) := by
      have h68 : 2 ^ k - 6 = 2 + (2 ^ k - 8) := by omega
      rw [h68, mul_add]; ring
    rw [halg]
    calc 2 * ((2 ^ k - 1) * (2 ^ k - 2)) + (2 ^ k - 1) * (2 ^ k - 2) * (2 ^ k - 8)
        ≤ 2 * (6 * M1.card) + 12 * M2.card := Nat.add_le_add (Nat.mul_le_mul_left 2 hM1_lb) hM2_lb
      _ = 12 * (M1.card + M2.card) := by ring
      _ ≤ 12 * (MaxSet (K := K)).card := Nat.mul_le_mul_left 12 h12sum

private lemma empty_robust_of_dim1 [Fintype K] (tr : K →ₗ[F] F) (htr : tr ≠ 0)
    (hk1 : Module.finrank F K = 1) (e : ℕ) :
    (0 : K) ∉ (∅ : Finset K) ∧
    ∀ S ∈ (MaxSet (K := K)), ∀ T ∈ (MaxSet (K := K)), S ≠ T → e + 1 ≤ ((∅ : Finset K) ∩ (S \ T)).card := by
  let : Fintype (K →ₗ[F] F) := Fintype.ofEquiv _ (dualEquivFun K).symm
  have hcardK2 : Fintype.card K = 2 := by rw [(dual_card_eq (K := K)).1, hk1]; decide
  have hKnz1 : (Knz (K := K)) = {1} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨(mem_Knz 1).mpr one_ne_zero, fun z hz => ?_⟩
    have hz0 : z ≠ 0 := (mem_Knz z).mp hz
    by_contra hz1
    have hcard3 : ({0, 1, z} : Finset K).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [zero_ne_one, hz0.symm]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hz1]), Finset.card_singleton]
    have hle := Finset.card_le_card (Finset.subset_univ ({0, 1, z} : Finset K))
    rw [hcard3, Finset.card_univ, hcardK2] at hle; omega
  have hF1 : Feasible ({1} : Finset K) := by
    refine Feasible_two tr 0 htr {1} (by simp [zero_ne_one]) (fun z hz => ?_)
    rw [Finset.mem_singleton.mp hz, inv_one]; left; intro htr1
    apply htr; ext x
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hx1 : x = 1 := Finset.mem_singleton.mp (hKnz1 ▸ (mem_Knz x).mpr hx0)
      subst hx1; simp [htr1]
  have hEq1 : ∀ M ∈ (MaxSet (K := K)), M = {1} := by
    intro M hM
    have hMM := (mem_MaxSet M).mp hM
    have hsub : M ⊆ {1} := by
      rw [← hKnz1]; intro x hx; exact (mem_Knz x).mpr (fun h0 => hMM.1.1 (h0 ▸ hx))
    apply Finset.Subset.antisymm hsub
    intro x hx; rw [Finset.mem_singleton.mp hx]; by_contra h1M
    have hins : insert (1 : K) M = {1} :=
      Finset.Subset.antisymm (Finset.insert_subset (Finset.mem_singleton_self 1) hsub)
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self 1 M))
    exact hMM.2 1 one_ne_zero h1M (by rw [hins]; exact hF1)
  refine ⟨by simp, fun S hS T hT hne => ?_⟩
  exact (hne ((hEq1 S hS).trans (hEq1 T hT).symm)).elim

private lemma exists_robust_small [Fintype K] (tr : K →ₗ[F] F) (htr : tr ≠ 0)
    (hkodd : Module.finrank F K % 2 = 1) (e : ℕ)
    (hcond : Module.finrank F K = 1 ∨ e < 2 ^ (Module.finrank F K - 4)) :
    ∃ U : Finset K,
      ((0 : K) ∉ U ∧ ∀ S ∈ (MaxSet (K := K)), ∀ T ∈ (MaxSet (K := K)), S ≠ T → e + 1 ≤ (U ∩ (S \ T)).card) ∧
      U.card ≤ 192 * (Module.finrank F K + e) := by
  set k := Module.finrank F K
  have hkpos : 1 ≤ k := by omega
  by_cases hk1 : k = 1
  · exact ⟨∅, empty_robust_of_dim1 tr htr hk1 e, by simp⟩
  · have hed : e < 2 ^ (k - 4) := hcond.resolve_left hk1
    have hk3 : 3 ≤ k := by omega
    let m : ℕ := 192 * (k + e)
    by_cases hNle : (Knz (K := K)).card ≤ m
    · refine ⟨Knz, ⟨fun h => (mem_Knz 0).mp h rfl, fun S hS T hT hne => ?_⟩, hNle⟩
      have hMS := (mem_MaxSet S).mp hS
      have hsub : S \ T ⊆ Knz := fun z hz =>
        (mem_Knz z).mpr (fun h0 => hMS.1.1 (h0 ▸ (Finset.mem_sdiff.mp hz).1))
      rw [Finset.inter_eq_right.mpr hsub]
      have hge : 2 ^ (k - 4) ≤ (S \ T).card := diff_ge_delta tr htr hk3 S T hS hT hne
      omega
    · have hm_le : m ≤ (Knz (K := K)).card := by omega
      have hKnz_pos : 0 < (Knz (K := K)).card := by omega
      have hk4 : 4 ≤ k := by
        by_contra hlt
        have hk3eq : k = 3 := by omega
        have hc := card_Knz (K := K)
        change (Knz (K := K)).card = 2 ^ k - 1 at hc
        rw [hc, hk3eq] at hNle; dsimp only [m] at hNle; omega
      let Pairs : Finset (Finset K × Finset K) :=
        ((MaxSet (K := K)) ×ˢ (MaxSet (K := K))).filter (fun p => p.1 ≠ p.2)
      let BadFor : Finset K × Finset K → Finset (Finset K) := fun p =>
        ((Knz (K := K)).powersetCard m).filter (fun U => (U ∩ (p.1 \ p.2)).card ≤ e)
      have hPairs_le : Pairs.card ≤ 2 ^ (6 * k) := by
        have hMle := MaxSet_card_le tr htr
        calc Pairs.card ≤ ((MaxSet (K := K)) ×ˢ (MaxSet (K := K))).card := Finset.card_filter_le _ _
          _ = (MaxSet (K := K)).card * (MaxSet (K := K)).card := Finset.card_product _ _
          _ ≤ 2 ^ (3 * k) * 2 ^ (3 * k) := Nat.mul_le_mul hMle hMle
          _ = 2 ^ (6 * k) := by rw [← pow_add]; congr 1; omega
      have hch_pos : 0 < (Knz (K := K)).card.choose m := Nat.choose_pos hm_le
      have hUnion_lt :
          32 ^ m * (Pairs.biUnion BadFor).card < 32 ^ m * ((Knz (K := K)).powersetCard m).card := by
        rw [Finset.card_powersetCard]
        calc 32 ^ m * (Pairs.biUnion BadFor).card
            ≤ 32 ^ m * ∑ p ∈ Pairs, (BadFor p).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
          _ = ∑ p ∈ Pairs, 32 ^ m * (BadFor p).card := Finset.mul_sum _ _ _
          _ ≤ ∑ _p ∈ Pairs, 2 ^ e * 31 ^ m * (Knz (K := K)).card.choose m := by
              refine Finset.sum_le_sum (fun p hp => ?_)
              rcases Finset.mem_filter.mp hp with ⟨hpMM, hne⟩
              rcases Finset.mem_product.mp hpMM with ⟨hS, hT⟩
              have hMS := (mem_MaxSet p.1).mp hS
              have hDA : p.1 \ p.2 ⊆ Knz := fun z hz =>
                (mem_Knz z).mpr (fun h0 => hMS.1.1 (h0 ▸ (Finset.mem_sdiff.mp hz).1))
              have hge : 2 ^ (k - 4) ≤ (p.1 \ p.2).card := diff_ge_delta tr htr hk3 p.1 p.2 hS hT hne
              have hdens : (Knz (K := K)).card ≤ 16 * (p.1 \ p.2).card := by
                have h2k : 2 ^ k = 16 * 2 ^ (k - 4) := by
                  have h16 : (16 : ℕ) = 2 ^ 4 := by decide
                  rw [h16, ← pow_add]; congr 1; omega
                have hc : (Knz (K := K)).card = 2 ^ k - 1 := card_Knz (K := K)
                omega
              exact hypergeom_miss_bound Knz (p.1 \ p.2) hDA m e hm_le (by dsimp only [m]; omega) hKnz_pos hdens
          _ = Pairs.card * (2 ^ e * 31 ^ m * (Knz (K := K)).card.choose m) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 2 ^ (6 * k) * (2 ^ e * 31 ^ m * (Knz (K := K)).card.choose m) := Nat.mul_le_mul_right _ hPairs_le
          _ = (2 ^ (6 * k) * 2 ^ e * 31 ^ m) * (Knz (K := K)).card.choose m := by ring
          _ < 32 ^ m * (Knz (K := K)).card.choose m :=
              Nat.mul_lt_mul_of_pos_right (prob_budget_lt k e hkpos) hch_pos
      have hlt_card : (Pairs.biUnion BadFor).card < ((Knz (K := K)).powersetCard m).card :=
        Nat.lt_of_mul_lt_mul_left hUnion_lt
      have hexU : ∃ U ∈ (Knz (K := K)).powersetCard m, U ∉ Pairs.biUnion BadFor := by
        by_contra hall; push Not at hall
        have hle := Finset.card_le_card (show (Knz (K := K)).powersetCard m ⊆ Pairs.biUnion BadFor from hall)
        omega
      rcases hexU with ⟨U, hUm, hUgood⟩
      rcases Finset.mem_powersetCard.mp hUm with ⟨hUKnz, hUcard⟩
      refine ⟨U, ⟨fun h0 => (mem_Knz 0).mp (hUKnz h0) rfl, fun S hS T hT hne => ?_⟩, by omega⟩
      by_contra hlt; apply hUgood; rw [Finset.mem_biUnion]
      exact ⟨(S, T), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hS, hT⟩, hne⟩,
             Finset.mem_filter.mpr ⟨hUm, by dsimp only; omega⟩⟩

end FieldMaximal

private lemma main_proof :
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
    ∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
      let k := Module.finrank F K
      let serves := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Y : Finset K) =>
        let n := k+1
        let point : Fin n → K := Fin.cases 0 basis
        let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
        let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
            (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
        ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
          fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
            fits n n 1 (fun _ => residual T S z) (k/2)
      let maximal := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Z : Finset K) =>
        (0 : K) ∉ Z ∧ serves basis bit Z ∧
          ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves basis bit (insert z Z)
      k % 2 = 1 → ∀ e : ℕ,
        let delta : ℕ := 2^(k-4)
        let robust := fun (U : Finset K) =>
          (0 : K) ∉ U ∧
          ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
            ∀ S : Finset K, maximal basis bit S →
              ∀ E : Finset K, E.card ≤ e → ∀ T : Finset K, (0 : K) ∉ T →
                (serves basis bit (((U ∩ S) \ E) ∪ T) ↔ T ⊆ S)
        ((∃ U : Finset K, robust U ∧ U.card ≤ 192*(k+e)) ↔ k = 1 ∨ e < delta) ∧
          (∀ U : Finset K, robust U → 3 ≤ k →
            (2^k-1)*(e+1) ≤ delta*U.card ∧
            ((2^k-1)*(2^k-2)*(2^k-6)) *
              (∑ j ∈ Finset.range (e+1), Nat.choose U.card j) ≤ 12*2^U.card) := by
  classical
  intro nonlinear depths fits K _ _ _ _ k serves maximal hkodd e delta robust
  have hkpos : 1 ≤ k := by omega
  have : Finite K := Module.finite_of_finite F
  let : Fintype K := Fintype.ofFinite K
  let basis0 : Module.Basis (Fin k) F K := Module.finBasis F K
  let tr : K →ₗ[F] F := (LinearMap.proj (⟨0, hkpos⟩ : Fin k)).comp basis0.equivFun.toLinearMap
  have htr_ne : tr ≠ 0 := by
    intro h0
    have := LinearMap.congr_fun h0 (basis0 ⟨0, hkpos⟩)
    simp only [tr, LinearMap.comp_apply, LinearEquiv.coe_coe, basis0.equivFun_self,
      LinearMap.proj_apply, LinearMap.zero_apply] at this
    exact absurd this (by decide)
  have hserves_iff : ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
      ∀ Z : Finset K, (0 : K) ∉ Z → (serves basis bit Z ↔ Feasible Z) := by
    intro basis bit hbit Z hZ
    have h29 := PEqualNP.Outside.L_meta_29768 K k basis bit hbit hkodd 1 Z hZ
    change serves basis bit Z ↔ _ at h29
    rw [h29]
    constructor
    · rintro ⟨u, f, hz⟩
      exact ⟨hZ, u, f, fun z hzm => (minorSum_one_iff (fun i j => f i (z⁻¹ * u j))).mp (hz z hzm)⟩
    · rintro ⟨_, u, f, hz⟩
      exact ⟨u, f, fun z hzm => (minorSum_one_iff (fun i j => f i (z⁻¹ * u j))).mpr (hz z hzm)⟩
  have hmaximal_iff : ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
      ∀ Z : Finset K, maximal basis bit Z ↔ Maximal Z := by
    intro basis bit hbit Z
    constructor
    · rintro ⟨h0Z, hserv, hmax⟩
      refine ⟨(hserves_iff basis bit hbit Z h0Z).mp hserv, fun z hz0 hzZ hFins => ?_⟩
      have h0ins : (0 : K) ∉ insert z Z := by simp [hz0.symm, h0Z]
      exact hmax z hz0 hzZ ((hserves_iff basis bit hbit (insert z Z) h0ins).mpr hFins)
    · rintro ⟨hFZ, hM⟩
      refine ⟨hFZ.1, (hserves_iff basis bit hbit Z hFZ.1).mpr hFZ, fun z hz0 hzZ hserv => ?_⟩
      have h0ins : (0 : K) ∉ insert z Z := by simp [hz0.symm, hFZ.1]
      exact hM z hz0 hzZ ((hserves_iff basis bit hbit (insert z Z) h0ins).mp hserv)
  have hrobust_iff : ∀ U : Finset K,
      robust U ↔ ((0 : K) ∉ U ∧ ∀ S ∈ (MaxSet (K := K)), ∀ T ∈ (MaxSet (K := K)), S ≠ T → e + 1 ≤ (U ∩ (S \ T)).card) := by
    intro U
    constructor
    · rintro ⟨h0U, hrob⟩
      refine ⟨h0U, fun S hS T hT hne => ?_⟩
      have hMS := (mem_MaxSet S).mp hS
      have hMT := (mem_MaxSet T).mp hT
      by_contra hlt
      have hle : (U ∩ (S \ T)).card ≤ e := by omega
      have hspec := hrob basis0 tr htr_ne S ((hmaximal_iff basis0 tr htr_ne S).mpr hMS)
        (U ∩ (S \ T)) hle T hMT.1.1
      have h0lhs : (0 : K) ∉ ((U ∩ S) \ (U ∩ (S \ T))) ∪ T := by
        simp [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, h0U, hMT.1.1]
      have hsubT : ((U ∩ S) \ (U ∩ (S \ T))) ∪ T ⊆ T := by
        intro x hx; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hx
        rcases hx with ⟨⟨hxU, hxS⟩, hnot⟩ | hxT
        · by_contra hxT; exact hnot ⟨hxU, hxS, hxT⟩
        · exact hxT
      have hTsubS : T ⊆ S :=
        hspec.mp ((hserves_iff basis0 tr htr_ne _ h0lhs).mpr (Feasible_sub hMT.1 hsubT))
      have hEq : T = S := by
        apply Finset.Subset.antisymm hTsubS
        intro z hzS; by_contra hzT
        exact hMT.2 z (fun h0 => hMS.1.1 (h0 ▸ hzS)) hzT
          (Feasible_sub hMS.1 (Finset.insert_subset hzS hTsubS))
      exact hne hEq.symm
    · rintro ⟨h0U, hhit⟩
      refine ⟨h0U, fun basis bit hbit S hmaxS E hE T h0T => ?_⟩
      have hMS := (hmaximal_iff basis bit hbit S).mp hmaxS
      have h0lhs : (0 : K) ∉ ((U ∩ S) \ E) ∪ T := by
        simp [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, h0U, h0T]
      rw [hserves_iff basis bit hbit _ h0lhs]
      constructor
      · intro hFlhs
        rcases Feasible_in_MaxSet _ hFlhs with ⟨M, hM, hsubM⟩
        by_cases hSM : S = M
        · rw [hSM]; exact le_trans Finset.subset_union_right hsubM
        · exfalso
          have hcard := hhit S ((mem_MaxSet S).mpr hMS) M hM hSM
          have hne_rem : ((U ∩ (S \ M)) \ E).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
            have := Finset.card_le_card hemp; omega
          rcases hne_rem with ⟨z, hz⟩
          rcases Finset.mem_sdiff.mp hz with ⟨hzUSM, hzE⟩
          rcases Finset.mem_inter.mp hzUSM with ⟨hzU, hzSM⟩
          rcases Finset.mem_sdiff.mp hzSM with ⟨hzS, hzM⟩
          exact hzM (hsubM (Finset.mem_union_left T (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hzU, hzS⟩, hzE⟩)))
      · intro hTS
        exact Feasible_sub hMS.1 (Finset.union_subset (le_trans Finset.sdiff_subset Finset.inter_subset_right) hTS)
  constructor
  · constructor
    · rintro ⟨U, hrobU, _⟩
      by_cases hk1 : k = 1
      · exact Or.inl hk1
      · right
        have hk3 : 3 ≤ k := by omega
        have hrob' := (hrobust_iff U).mp hrobU
        have hsc := scaling_bound tr htr_ne hk3 hkodd e U hrob'.1 hrob'.2
        have hUle : U.card ≤ 2 ^ k - 1 := by
          have hsub : U ⊆ Knz := fun z hz => (mem_Knz z).mpr (fun h0 => hrob'.1 (h0 ▸ hz))
          have hc := card_Knz (K := K)
          change (Knz (K := K)).card = 2 ^ k - 1 at hc
          rw [← hc]; exact Finset.card_le_card hsub
        have h2k1_pos : 0 < 2 ^ k - 1 := by
          have : 8 ≤ 2 ^ k := le_trans (by decide : 8 = 2 ^ 3).le (Nat.pow_le_pow_right (by omega) hk3)
          omega
        have hmul : (2 ^ k - 1) * (e + 1) ≤ (2 ^ k - 1) * delta := by
          calc (2 ^ k - 1) * (e + 1) ≤ delta * U.card := hsc
            _ ≤ delta * (2 ^ k - 1) := Nat.mul_le_mul_left delta hUle
            _ = (2 ^ k - 1) * delta := mul_comm _ _
        have hle := Nat.le_of_mul_le_mul_left hmul h2k1_pos
        omega
    · intro hcond
      rcases exists_robust_small tr htr_ne hkodd e hcond with ⟨U, hrob', hUle⟩
      exact ⟨U, (hrobust_iff U).mpr hrob', hUle⟩
  · intro U hrobU hk3
    have hrob' := (hrobust_iff U).mp hrobU
    refine ⟨scaling_bound tr htr_ne hk3 hkodd e U hrob'.1 hrob'.2, ?_⟩
    have hpack := hamming_ball_packing U (MaxSet (K := K)) e hrob'.2
    have hMge := MaxSet_card_ge tr htr_ne hk3
    calc ((2 ^ k - 1) * (2 ^ k - 2) * (2 ^ k - 6)) *
            (∑ j ∈ Finset.range (e + 1), Nat.choose U.card j)
        ≤ (12 * (MaxSet (K := K)).card) * (∑ j ∈ Finset.range (e + 1), Nat.choose U.card j) :=
          Nat.mul_le_mul_right _ hMge
      _ = 12 * ((MaxSet (K := K)).card * (∑ j ∈ Finset.range (e + 1), Nat.choose U.card j)) := by ring
      _ ≤ 12 * 2 ^ U.card := Nat.mul_le_mul_left 12 hpack

end PEqualNP.Outside.L_meta_59528

theorem PEqualNP.Outside.L_meta_59528 : (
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
∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
  let k := Module.finrank F K
  let serves := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Y : Finset K) =>
    let n := k+1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)
  let maximal := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Z : Finset K) =>
    (0 : K) ∉ Z ∧ serves basis bit Z ∧
      ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves basis bit (insert z Z)
  k % 2 = 1 → ∀ e : ℕ,
    let delta : ℕ := 2^(k-4)
    let robust := fun (U : Finset K) =>
      (0 : K) ∉ U ∧
      ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
        ∀ S : Finset K, maximal basis bit S →
          ∀ E : Finset K, E.card ≤ e → ∀ T : Finset K, (0 : K) ∉ T →
            (serves basis bit (((U ∩ S) \ E) ∪ T) ↔ T ⊆ S)
    ((∃ U : Finset K, robust U ∧ U.card ≤ 192*(k+e)) ↔ k = 1 ∨ e < delta) ∧
      (∀ U : Finset K, robust U → 3 ≤ k →
        (2^k-1)*(e+1) ≤ delta*U.card ∧
        ((2^k-1)*(2^k-2)*(2^k-6)) *
          (∑ j ∈ Finset.range (e+1), Nat.choose U.card j) ≤ 12*2^U.card)
) := PEqualNP.Outside.L_meta_59528.main_proof
