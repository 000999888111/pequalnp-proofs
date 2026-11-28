import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_59371

abbrev F := ZMod 2

private lemma zmod2_cases (a : F) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod2_add_self (a : F) : a + a = 0 := by
  revert a; decide

private lemma zmod2_mul_self (a : F) : a * a = a := by
  revert a; decide

private lemma zmod2_neg_eq (a : F) : -a = a := by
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
  let : Fintype K := Fintype.ofFinite K
  let : Fintype (K →ₗ[F] F) := Fintype.ofEquiv _ (dualEquivFun K).symm
  let Φ : K → (K →ₗ[F] F) := fun r =>
    { toFun := fun x => α (r * x)
      map_add' := fun x y => by rw [mul_add, map_add]
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, mul_smul_comm, map_smul] }
  have hΦ_inj : Function.Injective Φ := by
    intro r1 r2 hEq
    by_contra hne
    have hr : r1 - r2 ≠ 0 := sub_ne_zero.mpr hne
    have hα_ex : ∃ y : K, α y ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hα (LinearMap.ext hall)
    rcases hα_ex with ⟨y, hy⟩
    have hval2 := LinearMap.congr_fun hEq ((r1 - r2)⁻¹ * y)
    dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at hval2
    have hdiff : α ((r1 - r2) * ((r1 - r2)⁻¹ * y)) = 0 := by
      rw [sub_mul, map_sub, hval2, sub_self]
    rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul] at hdiff
    exact hy hdiff
  have hcard : Fintype.card K = Fintype.card (K →ₗ[F] F) := by
    have ⟨h1, h2⟩ := dual_card_eq (K := K)
    omega
  have hΦ_surj : Function.Surjective Φ :=
    (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard⟩ |>.2
  rcases hΦ_surj β with ⟨r, hr⟩
  have hfrob_surj : Function.Surjective (fun y : K => y * y) :=
    Finite.injective_iff_surjective.mp char2_sq_inj
  rcases hfrob_surj r with ⟨γ, hγ⟩
  dsimp only at hγ
  refine ⟨fun p => if p.2 = 0 then 1 else γ,
          fun p => if p.2 = 0 then α else Φ (γ + 1), ?_⟩
  intro x
  dsimp only
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, mul_one]
  have hc : (Φ (γ + 1)) x = α (γ * x) + α x := by
    dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [add_mul, one_mul, map_add]
  have hd : (Φ (γ + 1)) (x * γ) = β x + α (γ * x) := by
    dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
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

private lemma card_filter_add_not {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter (fun x => ¬ p x)).card = Fintype.card α := by
  have hdisj : Disjoint (Finset.univ.filter p) (Finset.univ.filter (fun x => ¬ p x)) :=
    Finset.disjoint_filter.mpr (fun _ _ hp hnp => hnp hp)
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : (Finset.univ.filter p) ∪ (Finset.univ.filter (fun x => ¬ p x)) = Finset.univ := by
    ext x; simp [em]
  rw [hunion, Finset.card_univ]

private lemma card_affine_eq_one_ge {V : Type*} [AddCommGroup V] [Module F V]
    [Fintype V] [DecidableEq V]
    (κ : F) (L : V →ₗ[F] F) (h : ∃ v₀ : V, κ + L v₀ = 1) :
    Fintype.card V ≤ 2 * (Finset.univ.filter (fun v : V => κ + L v = 1)).card := by
  by_cases hL : L = 0
  · subst hL
    rcases h with ⟨v₀, hv₀⟩
    simp only [LinearMap.zero_apply, add_zero] at hv₀
    have hfilt : Finset.univ.filter (fun v : V => κ + (0 : V →ₗ[F] F) v = 1) = Finset.univ := by
      ext v; simp [hv₀]
    rw [hfilt, Finset.card_univ]
    omega
  · have hex : ∃ e : V, L e = 1 := by
      by_contra hall
      push Not at hall
      apply hL
      ext v
      rcases zmod2_cases (L v) with h0 | h1
      · exact h0
      · exact (hall v h1).elim
    rcases hex with ⟨e, he⟩
    let S1 := Finset.univ.filter (fun v : V => κ + L v = 1)
    let S0 := Finset.univ.filter (fun v : V => κ + L v ≠ 1)
    have hcard_eq : S0.card = S1.card := by
      refine Finset.card_bij (fun v _ => v + e) ?_ ?_ ?_
      · intro v hv
        simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and, map_add, he] at hv ⊢
        rcases zmod2_cases (κ + L v) with h0 | h1
        · rw [← add_assoc, h0]; decide
        · exact (hv h1).elim
      · intro v1 _ v2 _ hEq
        exact add_right_cancel hEq
      · intro v hv
        refine ⟨v - e, ?_, by simp⟩
        simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and, map_sub, he] at hv ⊢
        have hsub : κ + (L v - 1) = (κ + L v) + 1 := by
          rw [zmod2_sub_eq_add, add_assoc]
        rw [hsub, hv]
        decide
    have htot := card_filter_add_not (fun v : V => κ + L v = 1)
    change S1.card + S0.card = Fintype.card V at htot
    rw [hcard_eq] at htot
    dsimp only [S1] at htot
    omega

private lemma exists_dual_pair {V : Type*} [AddCommGroup V] [Module F V]
    (b c : V →ₗ[F] F) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c) :
    ∃ e1 e2 : V, b e1 = 1 ∧ c e1 = 0 ∧ b e2 = 0 ∧ c e2 = 1 := by
  have aux : ∀ (f g : V →ₗ[F] F), f ≠ 0 → g ≠ 0 → f ≠ g → ∃ e : V, f e = 1 ∧ g e = 0 := by
    intro f g hf hg hfg
    by_contra hall
    push Not at hall
    have hker : ∀ v : V, g v = 0 → f v = 0 := by
      intro v hgv
      rcases zmod2_cases (f v) with h0 | h1
      · exact h0
      · exact (hall v h1 hgv).elim
    have hg_ex : ∃ u : V, g u = 1 := by
      by_contra h0
      push Not at h0
      apply hg; ext v
      rcases zmod2_cases (g v) with hv0 | hv1
      · exact hv0
      · exact (h0 v hv1).elim
    rcases hg_ex with ⟨u, hu⟩
    have hrel : ∀ v : V, f v = g v * f u := by
      intro v
      have hgv : g (v - g v • u) = 0 := by
        simp [map_sub, map_smul, hu]
      have hfv := hker _ hgv
      simp only [map_sub, map_smul, smul_eq_mul] at hfv
      exact sub_eq_zero.mp hfv
    rcases zmod2_cases (f u) with hfu0 | hfu1
    · apply hf; ext v; rw [hrel v, hfu0, mul_zero]; rfl
    · apply hfg; ext v; rw [hrel v, hfu1, mul_one]
  rcases aux b c hb hc hbc with ⟨e1, h11, h12⟩
  rcases aux c b hc hb hbc.symm with ⟨e2, h22, h21⟩
  exact ⟨e1, e2, h11, h12, h21, h22⟩

private lemma card_one_prod_indep_ge {V : Type*} [AddCommGroup V] [Module F V]
    [Fintype V] [DecidableEq V]
    (κ : F) (L b c : V →ₗ[F] F) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c) :
    Fintype.card V ≤ 4 * (Finset.univ.filter (fun v : V => κ + L v + b v * c v = 1)).card := by
  classical
  rcases exists_dual_pair b c hb hc hbc with ⟨e1, e2, hb1, hc1, hb2, hc2⟩
  let K0 : Submodule F V := LinearMap.ker b ⊓ LinearMap.ker c
  let eV : (F × F) × K0 ≃ V :=
    { toFun := fun p => p.2.1 + p.1.1 • e1 + p.1.2 • e2
      invFun := fun v => ((b v, c v), ⟨v - b v • e1 - c v • e2, by
        constructor
        · simp [LinearMap.mem_ker, map_sub, map_smul, hb1, hb2]
        · simp [LinearMap.mem_ker, map_sub, map_smul, hc1, hc2]⟩)
      left_inv := fun ⟨⟨s, t⟩, ⟨k, hk1, hk2⟩⟩ => by
        have hbk : b k = 0 := hk1
        have hck : c k = 0 := hk2
        have hbv : b (k + s • e1 + t • e2) = s := by
          simp [map_add, map_smul, hbk, hb1, hb2]
        have hcv : c (k + s • e1 + t • e2) = t := by
          simp [map_add, map_smul, hck, hc1, hc2]
        apply Prod.ext
        · exact Prod.ext hbv hcv
        · apply Subtype.ext
          simp only [hbv, hcv]
          abel
      right_inv := fun v => by
        dsimp only
        abel }
  have hcardV : Fintype.card V = 4 * Fintype.card K0 := by
    rw [← Fintype.card_congr eV]
    simp [Fintype.card_prod, F]
  let S : Finset ((F × F) × K0) :=
    Finset.univ.filter (fun p => κ + L (eV p) + b (eV p) * c (eV p) = 1)
  have hcardS : S.card = (Finset.univ.filter (fun v : V => κ + L v + b v * c v = 1)).card := by
    refine Finset.card_bij (fun p _ => eV p) ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p1 _ p2 _ hEq
      exact eV.injective hEq
    · intro v hv
      refine ⟨eV.symm v, ?_, eV.apply_symm_apply v⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, eV.apply_symm_apply] at hv ⊢
      exact hv
  have hsurj : S.image Prod.snd = Finset.univ := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    have hbk : b k.1 = 0 := k.2.1
    have hck : c k.1 = 0 := k.2.2
    have hval : ∀ s t : F,
        κ + L (eV ((s, t), k)) + b (eV ((s, t), k)) * c (eV ((s, t), k)) =
        κ + L k.1 + s * L e1 + t * L e2 + s * t := by
      intro s t
      simp only [eV, Equiv.coe_fn_mk, map_add, map_smul, smul_eq_mul, hbk, hck,
        hb1, hb2, hc1, hc2, mul_one, mul_zero, zero_add, add_zero]
      ring
    have hsum1 :
        (κ + L k.1 + 0 * L e1 + 0 * L e2 + 0 * 0) +
        (κ + L k.1 + 1 * L e1 + 0 * L e2 + 1 * 0) +
        (κ + L k.1 + 0 * L e1 + 1 * L e2 + 0 * 1) +
        (κ + L k.1 + 1 * L e1 + 1 * L e2 + 1 * 1) = 1 := by
      generalize κ + L k.1 = x0
      generalize L e1 = x1
      generalize L e2 = x2
      revert x0 x1 x2; decide
    by_contra hall
    push Not at hall
    have hz : ∀ s t : F, κ + L k.1 + s * L e1 + t * L e2 + s * t = 0 := by
      intro s t
      have hnot : ((s, t), k) ∉ S := fun hmem => hall ((s, t), k) hmem rfl
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hval] at hnot
      rcases zmod2_cases (κ + L k.1 + s * L e1 + t * L e2 + s * t) with h0 | h1
      · exact h0
      · exact (hnot h1).elim
    rw [hz 0 0, hz 1 0, hz 0 1, hz 1 1] at hsum1
    exact absurd hsum1 (by decide)
  have hle : Fintype.card K0 ≤ S.card := by
    calc Fintype.card K0 = (Finset.univ : Finset K0).card := (Finset.card_univ).symm
      _ = (S.image Prod.snd).card := by rw [hsurj]
      _ ≤ S.card := Finset.card_image_le
  rw [hcardV, ← hcardS]
  omega

private lemma card_one_prod_dep_ge {V : Type*} [AddCommGroup V] [Module F V]
    [Fintype V] [DecidableEq V]
    (κ : F) (L b c : V →ₗ[F] F) (hdep : b = 0 ∨ c = 0 ∨ b = c)
    (h : ∃ v₀ : V, κ + L v₀ + b v₀ * c v₀ = 1) :
    Fintype.card V ≤ 2 * (Finset.univ.filter (fun v : V => κ + L v + b v * c v = 1)).card := by
  rcases hdep with rfl | rfl | rfl
  · simpa using card_affine_eq_one_ge κ L (by simpa using h)
  · simpa using card_affine_eq_one_ge κ L (by simpa using h)
  · have heq : ∀ v : V, κ + L v + b v * b v = κ + (L + b) v := by
      intro v
      simp only [LinearMap.add_apply, zmod2_mul_self, add_assoc]
    have h' : ∃ v₀ : V, κ + (L + b) v₀ = 1 := by
      rcases h with ⟨v₀, hv₀⟩; exact ⟨v₀, by rw [← heq]; exact hv₀⟩
    have hfilt : Finset.univ.filter (fun v : V => κ + L v + b v * b v = 1) =
        Finset.univ.filter (fun v : V => κ + (L + b) v = 1) := by
      ext v; simp [heq]
    rw [hfilt]
    exact card_affine_eq_one_ge κ (L + b) h'

private lemma card_two_prod_ge {V : Type*} [AddCommGroup V] [Module F V]
    [Fintype V] [DecidableEq V]
    (κ : F) (L a d b c : V →ₗ[F] F)
    (h : ∃ v₀ : V, κ + L v₀ + a v₀ * d v₀ + b v₀ * c v₀ = 1) :
    Fintype.card V ≤
      4 * (Finset.univ.filter (fun v : V => κ + L v + a v * d v + b v * c v = 1)).card := by
  classical
  by_cases ha : a = 0
  · subst ha
    have h1 : ∃ v₀ : V, κ + L v₀ + b v₀ * c v₀ = 1 := by simpa using h
    have hfilt : Finset.univ.filter (fun v : V => κ + L v + (0 : V →ₗ[F] F) v * d v + b v * c v = 1) =
        Finset.univ.filter (fun v : V => κ + L v + b v * c v = 1) := by
      ext v; simp
    rw [hfilt]
    by_cases hind : b ≠ 0 ∧ c ≠ 0 ∧ b ≠ c
    · exact card_one_prod_indep_ge κ L b c hind.1 hind.2.1 hind.2.2
    · have hdep : b = 0 ∨ c = 0 ∨ b = c := by tauto
      have := card_one_prod_dep_ge κ L b c hdep h1
      omega
  · have hex : ∃ e : V, a e = 1 := by
      by_contra hall
      push Not at hall
      apply ha; ext v
      rcases zmod2_cases (a v) with h0 | h1
      · exact h0
      · exact (hall v h1).elim
    rcases hex with ⟨e, he⟩
    let U : Submodule F V := LinearMap.ker a
    let eU : F × U ≃ V :=
      { toFun := fun p => p.2.1 + p.1 • e
        invFun := fun v => (a v, ⟨v - a v • e, by simp [U, LinearMap.mem_ker, map_sub, map_smul, he]⟩)
        left_inv := fun ⟨s, ⟨u, hu⟩⟩ => by
          have hau : a u = 0 := hu
          have hav : a (u + s • e) = s := by simp [map_add, map_smul, hau, he]
          apply Prod.ext
          · exact hav
          · apply Subtype.ext
            simp only [hav]
            abel
        right_inv := fun v => by dsimp only; abel }
    have hcardV : Fintype.card V = 2 * Fintype.card U := by
      rw [← Fintype.card_congr eU]
      simp [Fintype.card_prod, F]
    let g : V → F := fun v => κ + L v + a v * d v + b v * c v
    let LU : U →ₗ[F] F := L.comp U.subtype
    let dU : U →ₗ[F] F := d.comp U.subtype
    let bU : U →ₗ[F] F := b.comp U.subtype
    let cU : U →ₗ[F] F := c.comp U.subtype
    let κ1 : F := κ + L e + d e + b e * c e
    let L1 : U →ₗ[F] F := LU + dU + b e • cU + c e • bU
    have hg0 : ∀ u : U, g (eU (0, u)) = κ + LU u + bU u * cU u := by
      intro u
      have hau : a u.1 = 0 := u.2
      simp only [g, eU, Equiv.coe_fn_mk, zero_smul, add_zero, hau, zero_mul, LU, bU, cU,
        LinearMap.comp_apply, Submodule.coe_subtype]
    have hg1 : ∀ u : U, g (eU (1, u)) = κ1 + L1 u + bU u * cU u := by
      intro u
      have hau : a u.1 = 0 := u.2
      simp only [g, eU, Equiv.coe_fn_mk, one_smul, map_add, hau, zero_add, he, one_mul,
        κ1, L1, LU, dU, bU, cU, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.comp_apply, Submodule.coe_subtype]
      ring
    let S0 := Finset.univ.filter (fun u : U => κ + LU u + bU u * cU u = 1)
    let S1 := Finset.univ.filter (fun u : U => κ1 + L1 u + bU u * cU u = 1)
    have htot : (Finset.univ.filter (fun v : V => g v = 1)).card = S0.card + S1.card := by
      let T : Finset (F × U) := Finset.univ.filter (fun p => g (eU p) = 1)
      have hcardT : (Finset.univ.filter (fun v : V => g v = 1)).card = T.card := by
        refine Finset.card_bij (fun v _ => eU.symm v) ?_ ?_ ?_
        · intro v hv
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, eU.apply_symm_apply] at hv ⊢
          exact hv
        · intro v1 _ v2 _ hEq; exact eU.symm.injective hEq
        · intro p hp
          refine ⟨eU p, ?_, eU.symm_apply_apply p⟩
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
      have hsplit : T = S0.image (fun u => ((0 : F), u)) ∪ S1.image (fun u => ((1 : F), u)) := by
        ext ⟨s, u⟩
        simp only [T, S0, S1, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
        rcases zmod2_cases s with rfl | rfl
        · simp [hg0]
        · simp [hg1]
      have hdisj : Disjoint (S0.image (fun u => ((0 : F), u))) (S1.image (fun u => ((1 : F), u))) := by
        rw [Finset.disjoint_left]
        intro p hp0 hp1
        rcases Finset.mem_image.mp hp0 with ⟨u0, _, rfl⟩
        rcases Finset.mem_image.mp hp1 with ⟨u1, _, hEq⟩
        have h01 : (0 : F) = 1 := (Prod.mk.inj hEq).1.symm
        exact absurd h01 (by decide)
      rw [hcardT, hsplit, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    change Fintype.card V ≤ 4 * (Finset.univ.filter (fun v : V => g v = 1)).card
    rw [hcardV, htot]
    by_cases hind : bU ≠ 0 ∧ cU ≠ 0 ∧ bU ≠ cU
    · have h0 := card_one_prod_indep_ge κ LU bU cU hind.1 hind.2.1 hind.2.2
      have h1 := card_one_prod_indep_ge κ1 L1 bU cU hind.1 hind.2.1 hind.2.2
      dsimp only [S0, S1]
      omega
    · have hdep : bU = 0 ∨ cU = 0 ∨ bU = cU := by tauto
      rcases h with ⟨v₀, hv₀⟩
      have hv₀' : g (eU (eU.symm v₀)) = 1 := by rw [eU.apply_symm_apply]; exact hv₀
      rcases hPair : eU.symm v₀ with ⟨s₀, u₀⟩
      rw [hPair] at hv₀'
      rcases zmod2_cases s₀ with rfl | rfl
      · rw [hg0] at hv₀'
        have h0 := card_one_prod_dep_ge κ LU bU cU hdep ⟨u₀, hv₀'⟩
        dsimp only [S0, S1]
        omega
      · rw [hg1] at hv₀'
        have h1 := card_one_prod_dep_ge κ1 L1 bU cU hdep ⟨u₀, hv₀'⟩
        dsimp only [S0, S1]
        omega

private lemma card_coset_Q4_ne_zero_le {K : Type} [Field K] [Algebra F K]
    (a b c d : K →ₗ[F] F) (W : Submodule F K) [Fintype W] [DecidableEq W]
    (v : K) (hbad : ∃ w₀ : W, Q4 a b c d (v + w₀.1) = 0) :
    4 * (Finset.univ.filter (fun w : W => Q4 a b c d (v + w.1) ≠ 0)).card ≤
      3 * Fintype.card W := by
  let aW : W →ₗ[F] F := a.comp W.subtype
  let bW : W →ₗ[F] F := b.comp W.subtype
  let cW : W →ₗ[F] F := c.comp W.subtype
  let dW : W →ₗ[F] F := d.comp W.subtype
  let κ : F := 1 + a v + d v + a v * d v + b v * c v
  let L : W →ₗ[F] F := aW + dW + a v • dW + d v • aW + b v • cW + c v • bW
  have hform : ∀ w : W, 1 + Q4 a b c d (v + w.1) = κ + L w + aW w * dW w + bW w * cW w := by
    intro w
    simp only [Q4, κ, L, aW, bW, cW, dW, map_add, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, LinearMap.comp_apply, Submodule.coe_subtype]
    ring
  have hiff : ∀ w : W, Q4 a b c d (v + w.1) = 0 ↔ κ + L w + aW w * dW w + bW w * cW w = 1 := by
    intro w
    rw [← hform w]
    rcases zmod2_cases (Q4 a b c d (v + w.1)) with h0 | h1
    · simp [h0]
    · simp [h1]
  rcases hbad with ⟨w₀, hw₀⟩
  have hzero := card_two_prod_ge κ L aW dW bW cW ⟨w₀, (hiff w₀).mp hw₀⟩
  have hfilt : Finset.univ.filter (fun w : W => Q4 a b c d (v + w.1) = 0) =
      Finset.univ.filter (fun w : W => κ + L w + aW w * dW w + bW w * cW w = 1) := by
    ext w; simp [hiff]
  rw [← hfilt] at hzero
  have htot := card_filter_add_not (fun w : W => Q4 a b c d (v + w.1) = 0)
  change (Finset.univ.filter (fun w : W => Q4 a b c d (v + w.1) = 0)).card +
      (Finset.univ.filter (fun w : W => Q4 a b c d (v + w.1) ≠ 0)).card = Fintype.card W at htot
  omega

private lemma pow_count_lt (k : ℕ) (hk : 1 ≤ k) :
    2 ^ (4 * k) * 3 ^ (12 * k) < 4 ^ (12 * k) := by
  have h1 : 2 ^ (4 * k) * 3 ^ (12 * k) = (2 ^ 4 * 3 ^ 12) ^ k := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  have h2 : 4 ^ (12 * k) = (4 ^ 12) ^ k := by
    rw [← pow_mul]
  rw [h1, h2]
  exact Nat.pow_lt_pow_left (by decide) (by omega)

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
      3 ≤ k → k % 2 = 1 → ∀ W : Submodule F K, Module.finrank F W + 2 = k →
        let forces := fun (S : Finset K) =>
          (∀ z ∈ S, z⁻¹ ∉ W) ∧
          ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
            ∀ T : Finset K, (0 : K) ∉ T →
              (serves basis bit (S ∪ T) ↔ ∀ z ∈ T, z⁻¹ ∉ W)
        (∃ S : Finset K, forces S ∧ S.card ≤ 36*k) ∧
          ∀ S : Finset K, forces S →
            Submodule.span F (Set.image (fun z : K => z⁻¹) (↑S : Set K)) = ⊤ := by
  classical
  dsimp only
  intro K _ _ _ _ hk3 hkodd W hWdim
  set k := Module.finrank F K
  have : Finite K := Module.finite_of_finite F
  let : Fintype K := Fintype.ofFinite K
  let : Fintype W := Fintype.ofFinite W
  let : Fintype (K →ₗ[F] F) := Fintype.ofEquiv _ (dualEquivFun K).symm

  have hserves_iff : ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
      ∀ (Z : Finset K), (0 : K) ∉ Z →
        ((∃ (p : ℕ) (T : Fin p → Fin (k + 1) → Fin (k + 1) → Bool),
          (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin p → ℕ),
            PEqualNP.MetaComplexity.NestedCover.ReadsBack (k + 1 + (k + 1)) C ∧
            (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧
            C.gates.countP (fun g => (g.inputs.length == 2) &&
              xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
                  (xor (g.op.eval [true, false]) (g.op.eval [true, true]))) ≤ 1 ∧
            ∀ j : Fin p,
              (C.gates.foldl (fun (ds : List ℕ) g =>
                ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 +
                  (((g.inputs.length == 2) &&
                    xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
                        (xor (g.op.eval [true, false]) (g.op.eval [true, true]))).toNat)])
                (List.replicate (k + 1 + (k + 1)) 0)).getD (tap j) 0 ≤ 1 ∧
              PEqualNP.Represents.Represents (T j) ⟨C.gates, tap j⟩) ∧
          ∀ z ∈ Z, ∃ S : Finset (Fin p),
            ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin 1 → ℕ),
              PEqualNP.MetaComplexity.NestedCover.ReadsBack (k + 1 + (k + 1)) C ∧
              (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧
              C.gates.countP (fun g => (g.inputs.length == 2) &&
                xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
                    (xor (g.op.eval [true, false]) (g.op.eval [true, true]))) ≤ k / 2 ∧
              ∀ j : Fin 1,
                (C.gates.foldl (fun (ds : List ℕ) g =>
                  ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 +
                    (((g.inputs.length == 2) &&
                      xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
                          (xor (g.op.eval [true, false]) (g.op.eval [true, true]))).toNat)])
                  (List.replicate (k + 1 + (k + 1)) 0)).getD (tap j) 0 ≤ 1 ∧
                PEqualNP.Represents.Represents
                  (fun x y => xor (decide (bit (z * Fin.cases 0 basis x * Fin.cases 0 basis y) ≠ 0))
                    (((S.filter (fun i => T i x y)).card % 2) == 1))
                  ⟨C.gates, tap j⟩) ↔
         ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[F] F)),
           ∀ z ∈ Z,
             let H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) F := fun i j => f i (z⁻¹ * u j)
             H (0, 0) (0, 0) + H (0, 1) (0, 1) +
             H (0, 0) (0, 0) * H (0, 1) (0, 1) + H (0, 0) (0, 1) * H (0, 1) (0, 0) ≠ 0) := by
    intro basis bit hbit Z hZ
    have h29 := PEqualNP.Outside.L_meta_29768 K k basis bit hbit hkodd 1 Z hZ
    dsimp only at h29
    rw [h29]
    constructor
    · rintro ⟨u, f, hz⟩
      exact ⟨u, f, fun z hzm => (minorSum_one_iff (fun i j => f i (z⁻¹ * u j))).mp (hz z hzm)⟩
    · rintro ⟨u, f, hz⟩
      exact ⟨u, f, fun z hzm => (minorSum_one_iff (fun i j => f i (z⁻¹ * u j))).mpr (hz z hzm)⟩

  have hserves_two : ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
      ∀ (α β : K →ₗ[F] F), α ≠ 0 →
      ∀ (Z : Finset K), (0 : K) ∉ Z → (∀ z ∈ Z, α z⁻¹ ≠ 0 ∨ β z⁻¹ ≠ 0) →
        (∃ (p : ℕ) (T : Fin p → Fin (k + 1) → Fin (k + 1) → Bool),
          (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin p → ℕ),
            PEqualNP.MetaComplexity.NestedCover.ReadsBack (k + 1 + (k + 1)) C ∧
            (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧
            C.gates.countP (fun g => (g.inputs.length == 2) &&
              xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
                  (xor (g.op.eval [true, false]) (g.op.eval [true, true]))) ≤ 1 ∧
            ∀ j : Fin p,
              (C.gates.foldl (fun (ds : List ℕ) g =>
                ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 +
                  (((g.inputs.length == 2) &&
                    xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
                        (xor (g.op.eval [true, false]) (g.op.eval [true, true]))).toNat)])
                (List.replicate (k + 1 + (k + 1)) 0)).getD (tap j) 0 ≤ 1 ∧
              PEqualNP.Represents.Represents (T j) ⟨C.gates, tap j⟩) ∧
          ∀ z ∈ Z, ∃ S : Finset (Fin p),
            ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin 1 → ℕ),
              PEqualNP.MetaComplexity.NestedCover.ReadsBack (k + 1 + (k + 1)) C ∧
              (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧
              C.gates.countP (fun g => (g.inputs.length == 2) &&
                xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
                    (xor (g.op.eval [true, false]) (g.op.eval [true, true]))) ≤ k / 2 ∧
              ∀ j : Fin 1,
                (C.gates.foldl (fun (ds : List ℕ) g =>
                  ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 +
                    (((g.inputs.length == 2) &&
                      xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
                          (xor (g.op.eval [true, false]) (g.op.eval [true, true]))).toNat)])
                  (List.replicate (k + 1 + (k + 1)) 0)).getD (tap j) 0 ≤ 1 ∧
                PEqualNP.Represents.Represents
                  (fun x y => xor (decide (bit (z * Fin.cases 0 basis x * Fin.cases 0 basis y) ≠ 0))
                    (((S.filter (fun i => T i x y)).card % 2) == 1))
                  ⟨C.gates, tap j⟩) := by
    intro basis bit hbit α β hα Z hZ havoid
    rw [hserves_iff basis bit hbit Z hZ]
    rcases exists_uf_of_two_forms α β hα with ⟨u, f, huf⟩
    refine ⟨u, f, fun z hz => ?_⟩
    dsimp only
    rw [huf z⁻¹]
    exact (zmod2_or_ne_zero (α z⁻¹) (β z⁻¹)).mpr (havoid z hz)

  have hserves_to_Q4 : ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
      ∀ (Z : Finset K), (0 : K) ∉ Z →
        (∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[F] F)),
          ∀ z ∈ Z,
            let H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) F := fun i j => f i (z⁻¹ * u j)
            H (0, 0) (0, 0) + H (0, 1) (0, 1) +
            H (0, 0) (0, 0) * H (0, 1) (0, 1) + H (0, 0) (0, 1) * H (0, 1) (0, 0) ≠ 0) →
        ∃ (a b c d : K →ₗ[F] F), ∀ z ∈ Z, Q4 a b c d z⁻¹ ≠ 0 := by
    intro _ _ _ Z _ ⟨u, f, huf⟩
    let mkL : (K →ₗ[F] F) → K → (K →ₗ[F] F) := fun g t =>
      { toFun := fun x => g (x * t)
        map_add' := fun x y => by rw [add_mul, map_add]
        map_smul' := fun r x => by simp [map_smul] }
    refine ⟨mkL (f (0, 0)) (u (0, 0)), mkL (f (0, 0)) (u (0, 1)),
            mkL (f (0, 1)) (u (0, 0)), mkL (f (0, 1)) (u (0, 1)), ?_⟩
    intro z hz
    exact huf z hz

  rcases Submodule.exists_isCompl W with ⟨W', hcompl⟩
  have hW'dim : Module.finrank F W' = 2 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    omega
  let bW' : Module.Basis (Fin 2) F W' := Module.finBasisOfFinrankEq F W' hW'dim
  let eProd : (W × W') ≃ₗ[F] K := Submodule.prodEquivOfIsCompl W W' hcompl
  let eKW : K ≃ₗ[F] W × (Fin 2 → F) :=
    eProd.symm.trans (LinearEquiv.prodCongr (LinearEquiv.refl F W) bW'.equivFun)
  let α : K →ₗ[F] F := (LinearMap.proj (0 : Fin 2)).comp ((LinearMap.snd F W (Fin 2 → F)).comp eKW.toLinearMap)
  let β : K →ₗ[F] F := (LinearMap.proj (1 : Fin 2)).comp ((LinearMap.snd F W (Fin 2 → F)).comp eKW.toLinearMap)
  let e1 : K := eKW.symm (0, ![1, 0])
  let e2 : K := eKW.symm (0, ![0, 1])
  have hαe1 : α e1 = 1 := by simp [α, e1]
  have hβe1 : β e1 = 0 := by simp [β, e1]
  have hαe2 : α e2 = 0 := by simp [α, e2]
  have hβe2 : β e2 = 1 := by simp [β, e2]
  have hα_ne : α ≠ 0 := fun h => by
    have := LinearMap.congr_fun h e1
    simp only [hαe1, LinearMap.zero_apply] at this
    exact absurd this (by decide)
  have hβ_ne : β ≠ 0 := fun h => by
    have := LinearMap.congr_fun h e2
    simp only [hβe2, LinearMap.zero_apply] at this
    exact absurd this (by decide)
  have hmemW : ∀ x : K, x ∈ W ↔ α x = 0 ∧ β x = 0 := by
    intro x
    have hx_eq : eProd (eProd.symm x) = x := eProd.apply_symm_apply x
    constructor
    · intro hx
      have hsym : eProd.symm x = (⟨x, hx⟩, 0) := by
        apply eProd.injective
        rw [hx_eq]
        change x = x + (0 : K)
        simp
      simp [α, β, eKW, hsym]
    · rintro ⟨hαx, hβx⟩
      have hfun : bW'.equivFun (eProd.symm x).2 = 0 := by
        funext i
        fin_cases i
        · exact hαx
        · exact hβx
      have hsnd : (eProd.symm x).2 = 0 := bW'.equivFun.injective (by simpa using hfun)
      have hx' : x = ((eProd.symm x).1 : K) := by
        calc x = eProd (eProd.symm x) := hx_eq.symm
          _ = ((eProd.symm x).1 : K) + ((eProd.symm x).2 : K) := rfl
          _ = ((eProd.symm x).1 : K) := by rw [hsnd]; simp
      rw [hx']
      exact (eProd.symm x).1.2
  have he1_not : e1 ∉ W := fun h => by
    have := ((hmemW e1).mp h).1; rw [hαe1] at this; exact absurd this (by decide)
  have he2_not : e2 ∉ W := fun h => by
    have := ((hmemW e2).mp h).2; rw [hβe2] at this; exact absurd this (by decide)
  have he12_not : e1 + e2 ∉ W := fun h => by
    have := ((hmemW (e1 + e2)).mp h).1
    simp [map_add, hαe1, hαe2] at this
  have hdecomp : ∀ x : K, x - α x • e1 - β x • e2 ∈ W := by
    intro x
    rw [hmemW]
    constructor <;> simp [map_sub, map_smul, hαe1, hαe2, hβe1, hβe2]

  have hPart1 : ∃ S : Finset K,
      ((∀ z ∈ S, z⁻¹ ∉ W) ∧
       ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
         ∀ T : Finset K, (0 : K) ∉ T →
           ((∃ (p : ℕ) (T_1 : Fin p → Fin (k + 1) → Fin (k + 1) → Bool),
              (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin p → ℕ),
                PEqualNP.MetaComplexity.NestedCover.ReadsBack (k + 1 + (k + 1)) C ∧
                (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧
                C.gates.countP (fun g => (g.inputs.length == 2) &&
                  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
                      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))) ≤ 1 ∧
                ∀ j : Fin p,
                  (C.gates.foldl (fun (ds : List ℕ) g =>
                    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 +
                      (((g.inputs.length == 2) &&
                        xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
                            (xor (g.op.eval [true, false]) (g.op.eval [true, true]))).toNat)])
                    (List.replicate (k + 1 + (k + 1)) 0)).getD (tap j) 0 ≤ 1 ∧
                  PEqualNP.Represents.Represents (T_1 j) ⟨C.gates, tap j⟩) ∧
              ∀ z ∈ S ∪ T, ∃ S_1 : Finset (Fin p),
                ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin 1 → ℕ),
                  PEqualNP.MetaComplexity.NestedCover.ReadsBack (k + 1 + (k + 1)) C ∧
                  (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧
                  C.gates.countP (fun g => (g.inputs.length == 2) &&
                    xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
                        (xor (g.op.eval [true, false]) (g.op.eval [true, true]))) ≤ k / 2 ∧
                  ∀ j : Fin 1,
                    (C.gates.foldl (fun (ds : List ℕ) g =>
                      ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 +
                        (((g.inputs.length == 2) &&
                          xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
                              (xor (g.op.eval [true, false]) (g.op.eval [true, true]))).toNat)])
                      (List.replicate (k + 1 + (k + 1)) 0)).getD (tap j) 0 ≤ 1 ∧
                    PEqualNP.Represents.Represents
                      (fun x y => xor (decide (bit (z * Fin.cases 0 basis x * Fin.cases 0 basis y) ≠ 0))
                        (((S_1.filter (fun i => T_1 i x y)).card % 2) == 1))
                      ⟨C.gates, tap j⟩) ↔
            ∀ z ∈ T, z⁻¹ ∉ W)) ∧
      S.card ≤ 36 * k := by
    let m : ℕ := 12 * k
    let Ω := (Fin m → W) × (Fin m → W) × (Fin m → W)
    let P4 := (K →ₗ[F] F) × (K →ₗ[F] F) × (K →ₗ[F] F) × (K →ₗ[F] F)
    let X : Ω → Finset K := fun ω =>
      (Finset.univ.image (fun i : Fin m => e1 + (ω.1 i).1)) ∪
      (Finset.univ.image (fun i : Fin m => e2 + (ω.2.1 i).1)) ∪
      (Finset.univ.image (fun i : Fin m => (e1 + e2) + (ω.2.2 i).1))
    let isBad : P4 → Prop := fun p =>
      ∃ x : K, x ∉ W ∧ Q4 p.1 p.2.1 p.2.2.1 p.2.2.2 x = 0
    let fooledBy : P4 → Finset Ω := fun p =>
      Finset.univ.filter (fun ω : Ω => ∀ x ∈ X ω, Q4 p.1 p.2.1 p.2.2.1 p.2.2.2 x ≠ 0)
    have hcardΩ : Fintype.card Ω = (Fintype.card W) ^ (3 * m) := by
      simp only [Ω, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      rw [← pow_add, ← pow_add]
      congr 1; omega
    have hcardP4 : Fintype.card P4 = 2 ^ (4 * k) := by
      have hD : Fintype.card (K →ₗ[F] F) = 2 ^ k := (dual_card_eq (K := K)).2
      simp only [P4, Fintype.card_prod, hD]
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1; omega
    have hfooled_bound : ∀ p : P4, isBad p →
        4 ^ m * (fooledBy p).card ≤ 3 ^ m * Fintype.card Ω := by
      intro p ⟨x0, hx0W, hqx0⟩
      let w0K : K := x0 - α x0 • e1 - β x0 • e2
      have hw0W : w0K ∈ W := hdecomp x0
      let w0 : W := ⟨w0K, hw0W⟩
      have hcases : (α x0 = 1 ∧ β x0 = 0) ∨ (α x0 = 0 ∧ β x0 = 1) ∨ (α x0 = 1 ∧ β x0 = 1) := by
        rcases zmod2_cases (α x0) with hα0 | hα1 <;> rcases zmod2_cases (β x0) with hβ0 | hβ1
        · exact (hx0W ((hmemW x0).mpr ⟨hα0, hβ0⟩)).elim
        · exact Or.inr (Or.inl ⟨hα0, hβ1⟩)
        · exact Or.inl ⟨hα1, hβ0⟩
        · exact Or.inr (Or.inr ⟨hα1, hβ1⟩)
      have hslot : ∀ (v : K), (∃ w : W, Q4 p.1 p.2.1 p.2.2.1 p.2.2.2 (v + w.1) = 0) →
          ∀ (proj : Ω → (Fin m → W)) (eSplit : Ω ≃ (Fin m → W) × (Fin m → W) × (Fin m → W)),
            (∀ ω, (eSplit ω).1 = proj ω) →
            (∀ ω ∈ fooledBy p, ∀ i : Fin m, Q4 p.1 p.2.1 p.2.2.1 p.2.2.2 (v + (proj ω i).1) ≠ 0) →
            4 ^ m * (fooledBy p).card ≤ 3 ^ m * Fintype.card Ω := by
        intro v hv proj eSplit hproj hok
        let G : Finset W := Finset.univ.filter (fun w : W => Q4 p.1 p.2.1 p.2.2.1 p.2.2.2 (v + w.1) ≠ 0)
        have hG : 4 * G.card ≤ 3 * Fintype.card W :=
          card_coset_Q4_ne_zero_le p.1 p.2.1 p.2.2.1 p.2.2.2 W v hv
        have hcard_le : (fooledBy p).card ≤ G.card ^ m * (Fintype.card W) ^ (2 * m) := by
          let Box : Finset ((Fin m → W) × (Fin m → W) × (Fin m → W)) :=
            (Fintype.piFinset (fun _ : Fin m => G)) ×ˢ
            (Finset.univ : Finset (Fin m → W)) ×ˢ
            (Finset.univ : Finset (Fin m → W))
          have hBox_card : Box.card = G.card ^ m * (Fintype.card W) ^ (2 * m) := by
            simp only [Box, Finset.card_product, Fintype.card_piFinset, Finset.prod_const,
              Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
            rw [← pow_add]
            congr 2; omega
          rw [← hBox_card]
          refine Finset.card_le_card_of_injOn (fun ω => eSplit ω) ?_ ?_
          · intro ω hω
            simp only [Box, Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset,
              Finset.mem_univ, and_true, hproj]
            intro i
            simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hok ω hω i
          · intro ω1 _ ω2 _ hEq
            exact eSplit.injective hEq
        calc 4 ^ m * (fooledBy p).card
            ≤ 4 ^ m * (G.card ^ m * (Fintype.card W) ^ (2 * m)) := Nat.mul_le_mul_left _ hcard_le
          _ = (4 * G.card) ^ m * (Fintype.card W) ^ (2 * m) := by rw [← mul_assoc, ← mul_pow]
          _ ≤ (3 * Fintype.card W) ^ m * (Fintype.card W) ^ (2 * m) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hG m)
          _ = 3 ^ m * ((Fintype.card W) ^ m * (Fintype.card W) ^ (2 * m)) := by
              rw [mul_pow, mul_assoc]
          _ = 3 ^ m * (Fintype.card W) ^ (3 * m) := by
              rw [← pow_add]; congr 2; omega
          _ = 3 ^ m * Fintype.card Ω := by rw [hcardΩ]
      rcases hcases with ⟨hα1, hβ0⟩ | ⟨hα0, hβ1⟩ | ⟨hα1, hβ1⟩
      · have hx0_eq : e1 + w0.1 = x0 := by
          dsimp only [w0, w0K]; rw [hα1, hβ0]; simp
        exact hslot e1 ⟨w0, by rw [hx0_eq]; exact hqx0⟩ (fun ω => ω.1) (Equiv.refl Ω)
          (fun _ => rfl) (fun ω hω i => by
            have hmem : e1 + (ω.1 i).1 ∈ X ω := by
              simp only [X, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
              exact Or.inl (Or.inl ⟨i, rfl⟩)
            exact (Finset.mem_filter.mp hω).2 _ hmem)
      · have hx0_eq : e2 + w0.1 = x0 := by
          dsimp only [w0, w0K]; rw [hα0, hβ1]; simp
        let e2Swap : Ω ≃ Ω :=
          { toFun := fun ⟨f1, f2, f3⟩ => (f2, f1, f3)
            invFun := fun ⟨f2, f1, f3⟩ => (f1, f2, f3)
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        exact hslot e2 ⟨w0, by rw [hx0_eq]; exact hqx0⟩ (fun ω => ω.2.1) e2Swap
          (fun _ => rfl) (fun ω hω i => by
            have hmem : e2 + (ω.2.1 i).1 ∈ X ω := by
              simp only [X, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
              exact Or.inl (Or.inr ⟨i, rfl⟩)
            exact (Finset.mem_filter.mp hω).2 _ hmem)
      · have hx0_eq : (e1 + e2) + w0.1 = x0 := by
          dsimp only [w0, w0K]; rw [hα1, hβ1]; simp only [one_smul]; abel
        let e3Swap : Ω ≃ Ω :=
          { toFun := fun ⟨f1, f2, f3⟩ => (f3, f1, f2)
            invFun := fun ⟨f3, f1, f2⟩ => (f1, f2, f3)
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        exact hslot (e1 + e2) ⟨w0, by rw [hx0_eq]; exact hqx0⟩ (fun ω => ω.2.2) e3Swap
          (fun _ => rfl) (fun ω hω i => by
            have hmem : (e1 + e2) + (ω.2.2 i).1 ∈ X ω := by
              simp only [X, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
              exact Or.inr ⟨i, rfl⟩
            exact (Finset.mem_filter.mp hω).2 _ hmem)
    let badSet : Finset P4 := Finset.univ.filter isBad
    have hbad_card : badSet.card ≤ 2 ^ (4 * k) := by
      calc badSet.card ≤ (Finset.univ : Finset P4).card := Finset.card_filter_le _ _
        _ = Fintype.card P4 := Finset.card_univ
        _ = 2 ^ (4 * k) := hcardP4
    have hUnion_bound : 4 ^ m * (badSet.biUnion fooledBy).card < 4 ^ m * Fintype.card Ω := by
      have hcardW_pos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨0⟩
      have hcardΩ_pos : 0 < Fintype.card Ω := by rw [hcardΩ]; exact pow_pos hcardW_pos _
      calc 4 ^ m * (badSet.biUnion fooledBy).card
          ≤ 4 ^ m * ∑ p ∈ badSet, (fooledBy p).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ p ∈ badSet, 4 ^ m * (fooledBy p).card := Finset.mul_sum _ _ _
        _ ≤ ∑ _p ∈ badSet, 3 ^ m * Fintype.card Ω := by
            refine Finset.sum_le_sum (fun p hp => ?_)
            exact hfooled_bound p (Finset.mem_filter.mp hp).2
        _ = badSet.card * (3 ^ m * Fintype.card Ω) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 ^ (4 * k) * (3 ^ m * Fintype.card Ω) := Nat.mul_le_mul_right _ hbad_card
        _ = (2 ^ (4 * k) * 3 ^ (12 * k)) * Fintype.card Ω := by rw [mul_assoc]
        _ < 4 ^ (12 * k) * Fintype.card Ω :=
            Nat.mul_lt_mul_of_pos_right (pow_count_lt k (by omega)) hcardΩ_pos
        _ = 4 ^ m * Fintype.card Ω := rfl
    have hlt_card : (badSet.biUnion fooledBy).card < (Finset.univ : Finset Ω).card := by
      rw [Finset.card_univ]
      exact Nat.lt_of_mul_lt_mul_left hUnion_bound
    have hex_good : ∃ ω : Ω, ω ∉ badSet.biUnion fooledBy := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset Ω) ⊆ badSet.biUnion fooledBy := fun ω _ => hall ω
      have := Finset.card_le_card hsub
      omega
    rcases hex_good with ⟨ω, hω_good⟩
    have hX_notW : ∀ x ∈ X ω, x ∉ W := by
      intro x hx
      simp only [X, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · exact fun h => he1_not (by simpa using W.sub_mem h (ω.1 i).2)
      · exact fun h => he2_not (by simpa using W.sub_mem h (ω.2.1 i).2)
      · exact fun h => he12_not (by simpa using W.sub_mem h (ω.2.2 i).2)
    have hX_card : (X ω).card ≤ 36 * k := by
      have h1 : (Finset.univ.image (fun i : Fin m => e1 + (ω.1 i).1)).card ≤ m := by
        simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin m)))
          (f := fun i : Fin m => e1 + (ω.1 i).1)
      have h2 : (Finset.univ.image (fun i : Fin m => e2 + (ω.2.1 i).1)).card ≤ m := by
        simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin m)))
          (f := fun i : Fin m => e2 + (ω.2.1 i).1)
      have h3 : (Finset.univ.image (fun i : Fin m => (e1 + e2) + (ω.2.2 i).1)).card ≤ m := by
        simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin m)))
          (f := fun i : Fin m => (e1 + e2) + (ω.2.2 i).1)
      calc (X ω).card
          ≤ ((Finset.univ.image (fun i : Fin m => e1 + (ω.1 i).1)) ∪
             (Finset.univ.image (fun i : Fin m => e2 + (ω.2.1 i).1))).card +
            (Finset.univ.image (fun i : Fin m => (e1 + e2) + (ω.2.2 i).1)).card :=
            Finset.card_union_le _ _
        _ ≤ (Finset.univ.image (fun i : Fin m => e1 + (ω.1 i).1)).card +
            (Finset.univ.image (fun i : Fin m => e2 + (ω.2.1 i).1)).card +
            (Finset.univ.image (fun i : Fin m => (e1 + e2) + (ω.2.2 i).1)).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ m + m + m := by omega
        _ = 36 * k := by dsimp only [m]; omega
    let S : Finset K := (X ω).image (fun x => x⁻¹)
    refine ⟨S, ⟨?_, ?_⟩, ?_⟩
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      rw [inv_inv]
      exact hX_notW x hx
    · intro basis bit hbit T h0T
      have h0S : (0 : K) ∉ S := by
        intro h0
        rcases Finset.mem_image.mp h0 with ⟨x, hx, hx0⟩
        have hxzero : x = 0 := inv_eq_zero.mp hx0
        subst hxzero
        exact hX_notW 0 hx W.zero_mem
      have h0ST : (0 : K) ∉ S ∪ T := by
        simp [Finset.mem_union, h0S, h0T]
      constructor
      · intro hserv z hzT
        rw [hserves_iff basis bit hbit (S ∪ T) h0ST] at hserv
        rcases hserves_to_Q4 basis bit hbit (S ∪ T) h0ST hserv with ⟨a, b, c, d, hQ⟩
        have hQ_X : ∀ x ∈ X ω, Q4 a b c d x ≠ 0 := by
          intro x hx
          have hmem : x⁻¹ ∈ S ∪ T := Finset.mem_union_left T (Finset.mem_image_of_mem _ hx)
          have := hQ x⁻¹ hmem
          rwa [inv_inv] at this
        have hnotBad : ¬ isBad (a, b, c, d) := by
          intro hbad
          apply hω_good
          rw [Finset.mem_biUnion]
          exact ⟨(a, b, c, d), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩,
                 Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ_X⟩⟩
        have hQ_Wc : ∀ x : K, x ∉ W → Q4 a b c d x ≠ 0 := by
          intro x hx h0
          exact hnotBad ⟨x, hx, h0⟩
        have hQ_W := Q4_eq_zero_on_W a b c d W e1 e2 he1_not he2_not he12_not hQ_Wc
        intro hzW
        exact hQ z (Finset.mem_union_right S hzT) (hQ_W z⁻¹ hzW)
      · intro hT
        apply hserves_two basis bit hbit α β hα_ne (S ∪ T) h0ST
        intro z hz
        have hzW : z⁻¹ ∉ W := by
          rcases Finset.mem_union.mp hz with hzS | hzT
          · rcases Finset.mem_image.mp hzS with ⟨x, hx, rfl⟩
            rw [inv_inv]; exact hX_notW x hx
          · exact hT z hzT
        by_contra hboth
        push Not at hboth
        exact hzW ((hmemW z⁻¹).mpr hboth)
    · exact le_trans Finset.card_image_le hX_card

  have hPart2 : ∀ S : Finset K,
      ((∀ z ∈ S, z⁻¹ ∉ W) ∧
       ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
         ∀ T : Finset K, (0 : K) ∉ T →
           ((∃ (p : ℕ) (T_1 : Fin p → Fin (k + 1) → Fin (k + 1) → Bool),
              (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin p → ℕ),
                PEqualNP.MetaComplexity.NestedCover.ReadsBack (k + 1 + (k + 1)) C ∧
                (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧
                C.gates.countP (fun g => (g.inputs.length == 2) &&
                  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
                      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))) ≤ 1 ∧
                ∀ j : Fin p,
                  (C.gates.foldl (fun (ds : List ℕ) g =>
                    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 +
                      (((g.inputs.length == 2) &&
                        xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
                            (xor (g.op.eval [true, false]) (g.op.eval [true, true]))).toNat)])
                    (List.replicate (k + 1 + (k + 1)) 0)).getD (tap j) 0 ≤ 1 ∧
                  PEqualNP.Represents.Represents (T_1 j) ⟨C.gates, tap j⟩) ∧
              ∀ z ∈ S ∪ T, ∃ S_1 : Finset (Fin p),
                ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin 1 → ℕ),
                  PEqualNP.MetaComplexity.NestedCover.ReadsBack (k + 1 + (k + 1)) C ∧
                  (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧
                  C.gates.countP (fun g => (g.inputs.length == 2) &&
                    xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
                        (xor (g.op.eval [true, false]) (g.op.eval [true, true]))) ≤ k / 2 ∧
                  ∀ j : Fin 1,
                    (C.gates.foldl (fun (ds : List ℕ) g =>
                      ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 +
                        (((g.inputs.length == 2) &&
                          xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
                              (xor (g.op.eval [true, false]) (g.op.eval [true, true]))).toNat)])
                      (List.replicate (k + 1 + (k + 1)) 0)).getD (tap j) 0 ≤ 1 ∧
                    PEqualNP.Represents.Represents
                      (fun x y => xor (decide (bit (z * Fin.cases 0 basis x * Fin.cases 0 basis y) ≠ 0))
                        (((S_1.filter (fun i => T_1 i x y)).card % 2) == 1))
                      ⟨C.gates, tap j⟩) ↔
            ∀ z ∈ T, z⁻¹ ∉ W)) →
      Submodule.span F (Set.image (fun z : K => z⁻¹) (↑S : Set K)) = ⊤ := by
    intro S ⟨hS_notW, hS_forces⟩
    by_contra hne_top
    let U : Submodule F K := Submodule.span F (Set.image (fun z : K => z⁻¹) (↑S : Set K))
    rcases Submodule.exists_isCompl U with ⟨U', hcomplU⟩
    have hU'_ne_bot : U' ≠ ⊥ := by
      intro hbot
      apply hne_top
      have hsup : U ⊔ U' = ⊤ := hcomplU.sup_eq_top
      rw [hbot, sup_bot_eq] at hsup
      exact hsup
    have hU'_dim_pos : 0 < Module.finrank F U' := by
      by_contra h0
      have hdim0 : Module.finrank F U' = 0 := by omega
      exact hU'_ne_bot (Submodule.finrank_eq_zero.mp hdim0)
    let bU' := Module.finBasis F U'
    let eUProd : (U × U') ≃ₗ[F] K := Submodule.prodEquivOfIsCompl U U' hcomplU
    let φ : K →ₗ[F] F :=
      (LinearMap.proj (⟨0, hU'_dim_pos⟩ : Fin (Module.finrank F U'))).comp
        (bU'.equivFun.toLinearMap.comp ((LinearMap.snd F U U').comp eUProd.symm.toLinearMap))
    have hφ_ne : φ ≠ 0 := by
      intro h0
      have hv := LinearMap.congr_fun h0 ((bU' ⟨0, hU'_dim_pos⟩ : U') : K)
      have hsym : eUProd.symm ((bU' ⟨0, hU'_dim_pos⟩ : U') : K) = (0, bU' ⟨0, hU'_dim_pos⟩) := by
        apply eUProd.injective
        rw [eUProd.apply_symm_apply]
        change ((bU' ⟨0, hU'_dim_pos⟩ : U') : K) = (0 : K) + ((bU' ⟨0, hU'_dim_pos⟩ : U') : K)
        simp
      simp [φ, hsym] at hv
    have hφ_U : ∀ u ∈ U, φ u = 0 := by
      intro u hu
      have hsym : eUProd.symm u = (⟨u, hu⟩, 0) := by
        apply eUProd.injective
        rw [eUProd.apply_symm_apply]
        change u = u + (0 : K)
        simp
      simp [φ, hsym]
    have hφ_S : ∀ z ∈ S, φ z⁻¹ = 0 := by
      intro z hz
      exact hφ_U z⁻¹ (Submodule.subset_span ⟨z, Finset.mem_coe.mpr hz, rfl⟩)
    let basis0 : Module.Basis (Fin k) F K := Module.finBasis F K
    have h0S : (0 : K) ∉ S := fun h0 => by
      have := hS_notW 0 h0
      rw [inv_zero] at this
      exact this W.zero_mem
    have hcontradict : ∀ (α' β' : K →ₗ[F] F), α' ≠ 0 →
        (∀ z ∈ S, α' z⁻¹ ≠ 0 ∨ β' z⁻¹ ≠ 0) →
        ∀ w0 : K, w0 ∈ W → (α' w0 ≠ 0 ∨ β' w0 ≠ 0) → False := by
      intro α' β' hα' hS' w0 hw0W hw0'
      have hw0_ne : w0 ≠ 0 := by
        rintro rfl
        simp at hw0'
      have hw0inv_ne : w0⁻¹ ≠ 0 := inv_ne_zero hw0_ne
      let T : Finset K := {w0⁻¹}
      have h0T : (0 : K) ∉ T := by simp [T, hw0inv_ne.symm]
      have h0ST : (0 : K) ∉ S ∪ T := by simp [Finset.mem_union, h0S, h0T]
      have hserv := hserves_two basis0 α hα_ne α' β' hα' (S ∪ T) h0ST (by
        intro z hz
        rcases Finset.mem_union.mp hz with hzS | hzT
        · exact hS' z hzS
        · have hzEq : z = w0⁻¹ := Finset.mem_singleton.mp hzT
          rw [hzEq, inv_inv]
          exact hw0')
      have hT_out := (hS_forces basis0 α hα_ne T h0T).mp hserv
      have hw0_out := hT_out w0⁻¹ (Finset.mem_singleton_self _)
      rw [inv_inv] at hw0_out
      exact hw0_out hw0W
    by_cases hφW : ∃ w0 ∈ W, φ w0 ≠ 0
    · rcases hφW with ⟨w0, hw0W, hφw0⟩
      let α' : K →ₗ[F] F := α + φ
      have hα'w0 : α' w0 ≠ 0 := by
        simp only [α', LinearMap.add_apply, ((hmemW w0).mp hw0W).1, zero_add]
        exact hφw0
      have hα'_ne : α' ≠ 0 := fun h => hα'w0 (by rw [h]; rfl)
      exact hcontradict α' β hα'_ne (fun z hz => by
        have hzW := hS_notW z hz
        have hα'z : α' z⁻¹ = α z⁻¹ := by simp [α', hφ_S z hz]
        rw [hα'z]
        by_contra hboth
        push Not at hboth
        exact hzW ((hmemW z⁻¹).mpr hboth)) w0 hw0W (Or.inl hα'w0)
    · push Not at hφW
      have hφ_comb : ∀ x : K, φ x = α x * φ e1 + β x * φ e2 := by
        intro x
        have h0 := hφW (x - α x • e1 - β x • e2) (hdecomp x)
        simp only [map_sub, map_smul, smul_eq_mul] at h0
        have hsub : φ x - α x * φ e1 - β x * φ e2 = 0 := h0
        calc φ x = (φ x - α x * φ e1 - β x * φ e2) + (α x * φ e1 + β x * φ e2) := by ring
          _ = α x * φ e1 + β x * φ e2 := by rw [hsub, zero_add]
      have hη_ex : ∃ η : K →ₗ[F] F, ∀ z ∈ S, η z⁻¹ ≠ 0 := by
        rcases zmod2_cases (φ e1) with h10 | h11 <;> rcases zmod2_cases (φ e2) with h20 | h21
        · exfalso; apply hφ_ne; ext x; rw [hφ_comb x, h10, h20]; simp
        · refine ⟨α, fun z hz hα0 => ?_⟩
          have hβ0 : β z⁻¹ = 0 := by
            have := hφ_S z hz
            rw [hφ_comb z⁻¹, h10, h21] at this
            simpa using this
          exact hS_notW z hz ((hmemW z⁻¹).mpr ⟨hα0, hβ0⟩)
        · refine ⟨β, fun z hz hβ0 => ?_⟩
          have hα0 : α z⁻¹ = 0 := by
            have := hφ_S z hz
            rw [hφ_comb z⁻¹, h11, h20] at this
            simpa using this
          exact hS_notW z hz ((hmemW z⁻¹).mpr ⟨hα0, hβ0⟩)
        · refine ⟨α, fun z hz hα0 => ?_⟩
          have hβ0 : β z⁻¹ = 0 := by
            have := hφ_S z hz
            rw [hφ_comb z⁻¹, h11, h21, hα0] at this
            simpa using this
          exact hS_notW z hz ((hmemW z⁻¹).mpr ⟨hα0, hβ0⟩)
      rcases hη_ex with ⟨η, hηS⟩
      have hW_dim_pos : 0 < Module.finrank F W := by omega
      let bW := Module.finBasis F W
      let ψ : K →ₗ[F] F :=
        (LinearMap.proj (⟨0, hW_dim_pos⟩ : Fin (Module.finrank F W))).comp
          (bW.equivFun.toLinearMap.comp ((LinearMap.fst F W (Fin 2 → F)).comp eKW.toLinearMap))
      let w0 : K := (bW ⟨0, hW_dim_pos⟩ : W).1
      have hw0W : w0 ∈ W := (bW ⟨0, hW_dim_pos⟩).2
      have hψw0 : ψ w0 = 1 := by
        have hsym : eProd.symm w0 = (bW ⟨0, hW_dim_pos⟩, 0) := by
          apply eProd.injective
          rw [eProd.apply_symm_apply]
          change w0 = w0 + (0 : K)
          simp
        simp [ψ, eKW, hsym]
      have hψ_ne : ψ ≠ 0 := fun h => by
        have := LinearMap.congr_fun h w0
        simp only [hψw0, LinearMap.zero_apply] at this
        exact absurd this (by decide)
      exact hcontradict ψ η hψ_ne (fun z hz => Or.inr (hηS z hz)) w0 hw0W
        (Or.inl (by rw [hψw0]; decide))
  exact ⟨hPart1, hPart2⟩

end PEqualNP.Outside.L_meta_59371

theorem PEqualNP.Outside.L_meta_59371 : (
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
  3 ≤ k → k % 2 = 1 → ∀ W : Submodule F K, Module.finrank F W + 2 = k →
    let forces := fun (S : Finset K) =>
      (∀ z ∈ S, z⁻¹ ∉ W) ∧
      ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
        ∀ T : Finset K, (0 : K) ∉ T →
          (serves basis bit (S ∪ T) ↔ ∀ z ∈ T, z⁻¹ ∉ W)
    (∃ S : Finset K, forces S ∧ S.card ≤ 36*k) ∧
      ∀ S : Finset K, forces S →
        Submodule.span F (Set.image (fun z : K => z⁻¹) (↑S : Set K)) = ⊤
) := PEqualNP.Outside.L_meta_59371.main_proof

