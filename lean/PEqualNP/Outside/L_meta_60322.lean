import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_60322

private theorem add_self_K {K : Type} [Field K] [Algebra (ZMod 2) K] (a : K) : a + a = 0 := by
  rw [← two_smul (ZMod 2) a, show (2 : ZMod 2) = 0 by decide, zero_smul]

private theorem theta {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    {k t : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K) (odd : k % 2 = 1) (ht : 2 * t ≤ k)
    (e : (Fin t → ZMod 2) →ₗ[ZMod 2] K) (he : Function.Injective e) :
    ∃ θ : K, ∀ x y : Fin t → ZMod 2, e x + θ * e y = 0 → x = 0 ∧ y = 0 := by
  classical
  have : Finite K := Module.finite_of_finite (ZMod 2)
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = 2 ^ k := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
      Module.finrank_eq_card_basis basis, Fintype.card_fin]
  let N : Finset (Fin t → ZMod 2) := Finset.univ.erase 0
  let B : Finset K := insert 0 ((N ×ˢ N).image fun p => e p.1 / e p.2)
  have hN : N.card = 2 ^ t - 1 := by
    simp [N, ZMod.card]
  have hB : B.card < Fintype.card K := by
    have h1 : B.card ≤ (2 ^ t - 1) * (2 ^ t - 1) + 1 := by
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, hN]
    rw [hK]
    refine lt_of_le_of_lt h1 ?_
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp
      omega
    · have h2 : 2 ^ (2 * t) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) ht
      have h3 : 2 ^ (2 * t) = 2 ^ t * 2 ^ t := by rw [two_mul, pow_add]
      have h4 : 2 ≤ 2 ^ t := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) h0
      obtain ⟨m, hm⟩ : ∃ m, 2 ^ t = m + 2 := ⟨2 ^ t - 2, by omega⟩
      rw [h3, hm] at h2
      rw [hm, show m + 2 - 1 = m + 1 by omega]
      nlinarith
  obtain ⟨θ, hθ⟩ : ∃ θ : K, θ ∉ B := by
    by_contra h
    push Not at h
    have : B = Finset.univ := Finset.eq_univ_of_forall h
    rw [this, Finset.card_univ] at hB
    exact lt_irrefl _ hB
  have hθ0 : θ ≠ 0 := fun h => hθ (h ▸ Finset.mem_insert_self _ _)
  refine ⟨θ, fun x y h => ?_⟩
  have hxy : e x = θ * e y := by
    calc e x = e x + (θ * e y + θ * e y) := by rw [add_self_K, add_zero]
      _ = (e x + θ * e y) + θ * e y := by rw [add_assoc]
      _ = θ * e y := by rw [h, zero_add]
  have hy : y = 0 := by
    by_contra hy
    have hey : e y ≠ 0 := fun h0 => hy (he (by rw [h0, map_zero]))
    have hx : x ≠ 0 := by
      intro hx
      rw [hx, map_zero] at hxy
      exact mul_ne_zero hθ0 hey hxy.symm
    apply hθ
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(x, y), ?_, ?_⟩)
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩⟩
    · rw [hxy, mul_div_cancel_right₀ _ hey]
  refine ⟨he ?_, hy⟩
  rw [hxy, hy, map_zero, mul_zero]


abbrev F := ZMod 2

private lemma zmod2_cases (a : F) : a = 0 ∨ a = 1 := by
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


private theorem erosion {point : Type} [DecidableEq point] [Finite point]
    (family : Finset point → Prop)
    (closed : ∀ {small large}, small ⊆ large → family large → family small)
    (bank : Finset point) (budget : ℕ) :
    (∀ target, Maximal family target → ∀ erased : Finset point, erased.card ≤ budget →
      ∀ extra : Finset point, family (((bank ∩ target) \ erased) ∪ extra) ↔ extra ⊆ target) ↔
    ∀ target rival, Maximal family target → Maximal family rival → target ≠ rival →
      budget < ((bank ∩ target) \ rival).card := by
  classical
  constructor
  · intro stable target rival htarget hrival distinct
    by_contra! small
    have stays : family (((bank ∩ target) \ ((bank ∩ target) \ rival)) ∪ rival) := by
      apply closed (large := rival) _ hrival.1
      intro x hx
      simp at hx
      tauto
    have subset := (stable target htarget _ small rival).mp stays
    exact distinct (Finset.Subset.antisymm (hrival.2 htarget.1 subset) subset)
  · intro gaps target htarget erased size extra
    constructor
    · intro works
      obtain ⟨rival, hin, hrival⟩ := Finite.exists_le_maximal works
      by_cases heq : target = rival
      · exact heq ▸ Finset.Subset.trans Finset.subset_union_right hin
      have contained : (bank ∩ target) \ rival ⊆ erased := by
        intro x hx
        obtain ⟨hselected, hout⟩ := Finset.mem_sdiff.mp hx
        by_contra hkeep
        exact hout (hin (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hselected, hkeep⟩)))
      exact False.elim ((gaps target rival htarget hrival heq).not_ge
        ((Finset.card_le_card contained).trans size))
    · intro sub
      exact closed (Finset.union_subset (Finset.sdiff_subset.trans Finset.inter_subset_right) sub)
        htarget.1

private abbrev Rows := F × F × F × F

private def val4 (row : Rows) : F :=
  row.1 + row.2.2.2 + row.1 * row.2.2.2 + row.2.1 * row.2.2.1

private def rows {K : Type} [Field K] [Algebra F K]
    (source : Fin 1 × Fin 2 → K) (forms : Fin 1 × Fin 2 → K →ₗ[F] F) : K →ₗ[F] Rows :=
  let entry := fun i j => (forms (0,i)).comp (LinearMap.mulRight F (source (0,j)))
  (entry 0 0).prod ((entry 0 1).prod ((entry 1 0).prod (entry 1 1)))

private def admissible {K : Type} [Field K] [Algebra F K] (sample : Finset K) : Prop :=
  ∃ source forms, ∀ z ∈ sample, val4 (rows source forms z⁻¹) ≠ 0

private theorem certified {K : Type} [Field K] [Algebra F K] {sample : Finset K}
    (works : admissible sample) : (0 : K) ∉ sample := by
  rintro h
  obtain ⟨source, forms, all⟩ := works
  simpa [val4] using all 0 h

private theorem hered {K : Type} [Field K] [Algebra F K] {small large : Finset K}
    (sub : small ⊆ large) (works : admissible large) : admissible small := by
  obtain ⟨source, forms, good⟩ := works
  exact ⟨source, forms, fun z hz => good z (sub hz)⟩

private def cover {K : Type} [Field K] [Fintype K] [Algebra F K]
    (probe : K →ₗ[F] Rows) : Finset K := Finset.univ.filter (fun z => val4 (probe z⁻¹) ≠ 0)

private theorem maximal_cover {K : Type} [Field K] [Fintype K] [Algebra F K]
    {target : Finset K} (h : Maximal admissible target) :
    ∃ source forms, target = cover (rows source forms) := by
  obtain ⟨source, forms, good⟩ := h.1
  refine ⟨source, forms, le_antisymm ?_ ?_⟩
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, good z hz⟩
  · apply h.2 ⟨source, forms, fun z hz => (Finset.mem_filter.mp hz).2⟩
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, good z hz⟩

private theorem plane_cert {K : Type} [Field K] [Algebra F K]
    (probe : K →ₗ[F] Rows) (w : K) (hit : val4 (probe w) ≠ 0) :
    ∃ left right : K →ₗ[F] F, left w = 1 ∧
      ∀ x, left x = left w → right x = right w → val4 (probe x) ≠ 0 := by
  let a := (LinearMap.fst F F (F × F × F)).comp probe
  let rest := (LinearMap.snd F F (F × F × F)).comp probe
  let b := (LinearMap.fst F F (F × F)).comp rest
  let tail := (LinearMap.snd F F (F × F)).comp rest
  let c := (LinearMap.fst F F F).comp tail
  let d := (LinearMap.snd F F F).comp tail
  have ident : ∀ x, val4 (probe x) = a x + d x + a x * d x + b x * c x := fun _ => rfl
  rw [ident] at hit
  have witness : ∀ a b c d : F, a + d + a*d + b*c ≠ 0 →
      (a = 1 ∧ c = 0) ∨ (d = 1 ∧ b = 0) ∨ (a+b = 1 ∧ c+d = 1) := by decide
  have back : ∀ a b c d : F,
      ((a = 1 ∧ c = 0) ∨ (d = 1 ∧ b = 0) ∨ (a+b = 1 ∧ c+d = 1)) →
      a + d + a*d + b*c ≠ 0 := by decide
  rcases witness _ _ _ _ hit with good | good | good
  · refine ⟨a,c,good.1,fun x hx hy => ?_⟩
    rw [ident]; exact back _ _ _ _ (Or.inl ⟨hx.trans good.1, hy.trans good.2⟩)
  · refine ⟨d,b,good.1,fun x hx hy => ?_⟩
    rw [ident]; exact back _ _ _ _ (Or.inr (Or.inl ⟨hx.trans good.1, hy.trans good.2⟩))
  · refine ⟨a+b,c+d,good.1,fun x hx hy => ?_⟩
    rw [ident]; exact back _ _ _ _ (Or.inr (Or.inr ⟨hx.trans good.1, hy.trans good.2⟩))

private theorem coset_loss {K : Type} [Field K] [Algebra F K] (rival : K →ₗ[F] Rows)
    (space : Submodule F K) [Fintype space] (w : K) (miss : val4 (rival w) = 0) :
    Fintype.card space ≤ 4 * (Finset.univ.filter
      (fun d : space => val4 (rival (w + d.1)) = 0)).card := by
  classical
  let a := (LinearMap.fst F F (F × F × F)).comp rival
  let rest := (LinearMap.snd F F (F × F × F)).comp rival
  let b := (LinearMap.fst F F (F × F)).comp rest
  let tail := (LinearMap.snd F F (F × F)).comp rest
  let c := (LinearMap.fst F F F).comp tail
  let d := (LinearMap.snd F F F).comp tail
  have bound := card_coset_Q4_ne_zero_le a b c d space w
    ⟨0, by rw [ZeroMemClass.coe_zero, add_zero]; exact miss⟩
  have count := card_filter_add_not (fun x : space => Q4 a b c d (w + x.1) = 0)
  change (Finset.univ.filter (fun x : space => Q4 a b c d (w+x.1) = 0)).card +
    (Finset.univ.filter (fun x : space => Q4 a b c d (w+x.1) ≠ 0)).card = _ at count
  change Fintype.card space ≤ 4 * (Finset.univ.filter (fun x : space => Q4 a b c d (w + x.1) = 0)).card
  omega

private theorem loss_bound {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Fintype K] [DecidableEq K] (target rival : K →ₗ[F] Rows) (w : K)
    (hit : val4 (target w) ≠ 0) (miss : val4 (rival w) = 0)
    (bank : Finset K) (threshold : ℕ) (small : ∀ f : K →ₗ[F] F,
      Nat.card {x : K // f x = 1 ∧ x⁻¹ ∉ bank} ≤ threshold) :
    2^(Module.finrank F K - 4) ≤ (((bank ∩ cover target) \ cover rival).card + threshold) := by
  classical
  obtain ⟨left,right,hone,guard⟩ := plane_cert target w hit
  let pair := left.prod right
  let space := LinearMap.ker pair
  letI : Fintype space := Fintype.ofFinite space
  let points := Finset.univ.filter (fun d : space => val4 (rival (w + d.1)) = 0)
  have enough := coset_loss rival space w miss
  change Fintype.card space ≤ 4 * points.card at enough
  have hr := pair.finrank_range_add_finrank_ker
  have hdim : Module.finrank F (LinearMap.range pair) ≤ 2 := by
    apply (Submodule.finrank_le _).trans
    simp [Module.finrank_prod]
  have strong : 2^(Module.finrank F K - 4) ≤ points.card := by
    by_cases hk : 4 ≤ Module.finrank F K
    · have hd : Module.finrank F K - 4 + 2 ≤ Module.finrank F space := by
        change _ ≤ Module.finrank F (LinearMap.ker pair)
        omega
      have hp := Nat.pow_le_pow_right (n := 2) (by decide) hd
      rw [pow_add] at hp
      rw [Module.card_eq_pow_finrank (K := F), show Fintype.card F = 2 by decide] at enough
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]
      exact Finset.card_pos.mpr ⟨0, by simpa [points] using miss⟩
  let image := points.image (fun d : space => (w + d.1)⁻¹)
  have same : image.card = points.card := Finset.card_image_of_injective _
    (fun _ _ h => Subtype.ext (add_left_cancel (inv_injective h)))
  let omitted := Finset.univ.filter (fun x : K => left x = 1 ∧ x⁻¹ ∉ bank)
  have count : omitted.card ≤ threshold := by
    simpa [omitted, Nat.card_eq_fintype_card, Fintype.card_subtype] using small left
  have subs : image ⊆ ((bank ∩ cover target) \ cover rival) ∪ omitted.image (fun x => x⁻¹) := by
    intro z hz
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
    have zero : pair d.1 = 0 := d.2
    have hl : left (w+d.1) = left w := by
      rw [map_add, show left d.1 = 0 from congrArg Prod.fst zero, add_zero]
    have hr' : right (w+d.1) = right w := by
      rw [map_add, show right d.1 = 0 from congrArg Prod.snd zero, add_zero]
    by_cases hb : (w + d.1)⁻¹ ∈ bank
    · apply Finset.mem_union_left
      simp only [cover, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and, inv_inv, not_not]
      exact ⟨⟨hb, guard _ hl hr'⟩, (Finset.mem_filter.mp hd).2⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨w+d.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.trans hone, hb⟩, rfl⟩
  have upper := (Finset.card_le_card subs).trans (Finset.card_union_le _ _)
  rw [same] at upper
  exact strong.trans (upper.trans (Nat.add_le_add_left (Finset.card_image_le.trans count) _))

private theorem full_maximal {K : Type} [Field K] [Algebra F K] [Fintype K]
    (source : Fin 1 × Fin 2 → K) (forms : Fin 1 × Fin 2 → K →ₗ[F] F)
    (onto : Function.Surjective (rows source forms)) : Maximal admissible (cover (rows source forms)) := by
  classical
  let probe := rows source forms
  constructor
  · exact ⟨source, forms, fun z hz => (Finset.mem_filter.mp hz).2⟩
  · rintro other ⟨source', forms', good⟩ sub z hz
    let next := rows source' forms'
    have agree : ∀ v, val4 (probe v) ≠ 0 → val4 (next v) ≠ 0 := by
      intro v hv
      have h := good v⁻¹ (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [inv_inv] using hv⟩))
      simpa only [inv_inv] using h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro no
    have six : ∀ m : Rows, val4 m = 0 → ∃ p q : Rows,
      val4 p ≠ 0 ∧ val4 q ≠ 0 ∧ val4 (p+q) ≠ 0 ∧ val4 (m+p) ≠ 0 ∧
      val4 (m+q) ≠ 0 ∧ val4 (m+(p+q)) ≠ 0 := by decide +kernel
    obtain ⟨p,q,hp,hq,hpq,hwp,hwq,hwpq⟩ := six _ no
    obtain ⟨x,hx⟩ := onto p
    obtain ⟨y,hy⟩ := onto q
    change probe x = p at hx
    change probe y = q at hy
    have pass (v : K) (h : val4 (probe v) ≠ 0) := agree v h
    have cube : ∀ m p q : Rows, val4 m ≠ 0 → val4 p ≠ 0 → val4 q ≠ 0 →
      val4 (p+q) ≠ 0 → val4 (m+p) ≠ 0 → val4 (m+q) ≠ 0 → val4 (m+(p+q)) = 0 := by decide +kernel
    have hyp := cube (next z⁻¹) (next x) (next y) (good z hz)
      (pass x (hx ▸ hp)) (pass y (hy ▸ hq))
    simp only [← map_add] at hyp
    apply (pass (z⁻¹ + (x+y)) (by simpa only [map_add,hx,hy] using hwpq))
    exact hyp (pass _ (by simpa only [map_add,hx,hy] using hpq))
      (pass _ (by simpa only [map_add,hx] using hwp)) (pass _ (by simpa only [map_add,hy] using hwq))

private theorem split_form {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    (space : Submodule F K) (hsize : 2 * Module.finrank F space ≤ Module.finrank F K)
    (odd : Module.finrank F K % 2 = 1) :
    ∃ scale : K, ∃ projection : K →ₗ[F] space,
      (∀ x : space, projection x = x) ∧ (∀ x : space, projection (scale*x) = 0) ∧
      (Nontrivial space → scale ≠ 0) := by
  classical
  let equiv := (Module.finBasis F space).equivFun.symm
  let emb := space.subtype.comp equiv.toLinearMap
  obtain ⟨scale, split⟩ := theta (Module.finBasis F K) odd hsize emb
    (space.subtype_injective.comp equiv.injective)
  let merge : space × space →ₗ[F] K :=
    (space.subtype.comp (LinearMap.fst F space space)) +
    ((LinearMap.mulLeft F scale).comp (space.subtype.comp (LinearMap.snd F space space)))
  have inj : LinearMap.ker merge = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨x,y⟩ h
    change (x : K) + scale*(y : K) = 0 at h
    have h' := split (equiv.symm x) (equiv.symm y) (by simpa [emb] using h)
    exact Prod.ext (equiv.symm.injective (by simpa using h'.1)) (equiv.symm.injective (by simpa using h'.2))
  obtain ⟨undo,hu⟩ := merge.exists_leftInverse_of_injective inj
  have spec (p : space × space) : undo (merge p) = p := LinearMap.congr_fun hu p
  have first (x : space) : merge (x,0) = x := by simp [merge]
  have second (x : space) : merge (0,x) = scale*x := by simp [merge]
  refine ⟨scale, (LinearMap.fst F space space).comp undo, ?_, ?_, ?_⟩
  · intro x; change (undo x).1 = x; rw [← first x,spec]
  · intro x; change (undo (scale*x)).1 = 0; rw [← second x,spec]
  · intro hscale heq
    obtain ⟨x,hx⟩ := exists_ne (0 : space)
    have h := second x
    rw [heq,zero_mul] at h
    exact hx (congrArg Prod.snd ((LinearMap.ker_eq_bot.mp inj) (by simpa using h : merge (0,x) = merge 0)))

private theorem realizing {K : Type} [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K]
    (picked : Finset K) (nonempty : picked.Nonempty) (weight : K →ₗ[F] F)
    (ones : ∀ w ∈ picked, weight w = 1) (odd : Module.finrank F K % 2 = 1)
    (room : 2*picked.card+2 ≤ Module.finrank F K) :
    ∃ source forms, Function.Surjective (rows source forms) ∧
      ∀ w ∈ picked, rows source forms w = (1,0,0,0) := by
  classical
  let core := Submodule.span F (picked : Set K)
  have bound : Module.finrank F core ≤ picked.card := finrank_span_finset_le_card _
  obtain ⟨y,hy⟩ : ∃ y : K, y ∉ core := by
    by_contra! all
    have ht : core = ⊤ := top_unique fun z _ => all z
    rw [ht,finrank_top] at bound
    omega
  let space := Submodule.span F ((insert y picked : Finset K) : Set K)
  have big : Module.finrank F space ≤ picked.card+1 :=
    (finrank_span_finset_le_card _).trans (Finset.card_insert_le _ _)
  obtain ⟨scale,proj,hid,hkill,hn⟩ := split_form space (by omega) odd
  have mem (z) (hz : z ∈ picked) : z ∈ space :=
    Submodule.subset_span (Finset.mem_insert_of_mem hz : z ∈ insert y picked)
  have my : y ∈ space := Submodule.subset_span (Finset.mem_insert_self y picked : y ∈ insert y picked)
  obtain ⟨x,hx⟩ := nonempty
  have xnz : x ≠ 0 := by intro he; simpa [he] using ones x hx
  letI : Nontrivial space := ⟨⟨⟨x,mem x hx⟩,0,fun he => xnz (congrArg Subtype.val he)⟩⟩
  have sn := hn inferInstance
  obtain ⟨sep,sepne,sepzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy inferInstance
  have vanish (z) (hz : z ∈ picked) : sep z = 0 := by
    apply (Submodule.mem_bot F).mp
    rw [← sepzero]
    exact ⟨z,Submodule.subset_span hz,rfl⟩
  let f := (weight.comp space.subtype).comp proj
  let g := (sep.comp space.subtype).comp proj
  let source : Fin 1 × Fin 2 → K := fun i => if i.2 = 0 then 1 else scale
  let forms : Fin 1 × Fin 2 → K →ₗ[F] F := fun i => if i.2 = 0 then f else g
  let probe := rows source forms
  have eqn (v : K) : probe v = (f v, f (v*scale), g v, g (v*scale)) := by
    simp [probe,rows,forms,source,LinearMap.mulRight_apply]
  have onspace (v : space) : probe v = (weight v,0,sep v,0) := by
    rw [eqn,mul_comm (v : K) scale]
    simp only [f,g,LinearMap.comp_apply,hid,hkill,Submodule.coe_subtype,ZeroMemClass.coe_zero,map_zero]
  have atx : probe x = (1,0,0,0) := (onspace ⟨x,mem x hx⟩).trans (by rw [ones x hx,vanish x hx])
  have aty : probe y = (weight y,0,1,0) := (onspace ⟨y,my⟩).trans (by rw [zmod2_eq_one_of_ne_zero sepne])
  have flat (a c : F) : ∃ v : K, probe v = (a,0,c,0) := by
    refine ⟨(a-c*weight y) • x + c • y,?_⟩
    rw [map_add,map_smul,map_smul,atx,aty]
    ext <;> simp [smul_eq_mul]
  refine ⟨source,forms,?_,fun z hz => (onspace ⟨z,mem z hz⟩).trans (by rw [ones z hz,vanish z hz])⟩
  rintro ⟨a,b,c,d⟩
  obtain ⟨v,hv⟩ := flat b d
  have hv' := (eqn v).symm.trans hv
  have hfv : f v = b := congrArg Prod.fst hv'
  have hgv : g v = d := congrArg (fun p : Rows => p.2.2.1) hv'
  obtain ⟨u,hu⟩ := flat (a-f (v/scale)) (c-g (v/scale))
  refine ⟨u + v/scale,?_⟩
  change probe (u + v/scale) = _
  rw [map_add,hu,eqn,div_mul_cancel₀ _ sn,hfv,hgv]
  ext <;> simp

private theorem fiber_size {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K] [Fintype K]
    (probe : K →ₗ[F] Rows) (onto : Function.Surjective probe) (row : Rows) :
    (Finset.univ.filter (fun x : K => probe x⁻¹ = row)).card = 2^(Module.finrank F K-4) := by
  classical
  obtain ⟨base,hbase⟩ := onto row
  let equiv : {x : K // probe x⁻¹ = row} ≃ LinearMap.ker probe :=
    { toFun := fun x => ⟨x.1⁻¹ - base, by change probe (x.1⁻¹-base) = 0; rw [map_sub,x.2,hbase,sub_self]⟩
      invFun := fun d => ⟨(d.1+base)⁻¹, by rw [inv_inv,map_add,show probe d.1 = 0 from d.2,zero_add,hbase]⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by simp) }
  letI : Fintype (LinearMap.ker probe) := Fintype.ofFinite _
  have dim := probe.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at dim
  have four : Module.finrank F Rows = 4 := by simp [Rows,Module.finrank_prod]
  rw [four] at dim
  rw [← Fintype.card_subtype _, Fintype.card_congr equiv, Module.card_eq_pow_finrank (K := F),
    show Fintype.card F = 2 by decide, show Module.finrank F (LinearMap.ker probe) = _ from (by omega : _ = Module.finrank F K-4)]

private theorem necessary {K : Type} [Field K] [Algebra F K] [DecidableEq K] [FiniteDimensional F K]
    [Fintype K] (odd : Module.finrank F K % 2 = 1) (bank : Finset K) (t : ℕ)
    (room : 2*t+5 ≤ Module.finrank F K)
    (separates : ∀ target rival : Finset K, Maximal admissible target → Maximal admissible rival →
      target ≠ rival → 2^(Module.finrank F K-4)-1-t < ((bank ∩ target) \ rival).card) :
    ∀ weight : K →ₗ[F] F, Nat.card {x : K // weight x = 1 ∧ x⁻¹ ∉ bank} ≤ t := by
  classical
  intro weight
  by_contra! many
  let missed := Finset.univ.filter (fun x : K => weight x = 1 ∧ x⁻¹ ∉ bank)
  have plenty : t+1 ≤ missed.card := by
    simpa [missed, Nat.card_eq_fintype_card,Fintype.card_subtype] using many
  obtain ⟨picked,sub,size⟩ := Finset.exists_subset_card_eq plenty
  have pick (w) (hw : w ∈ picked) := (Finset.mem_filter.mp (sub hw)).2
  obtain ⟨source,forms,onto,hpick⟩ := realizing picked (Finset.card_pos.mp (by omega)) weight
    (fun w hw => (pick w hw).1) odd (by omega)
  let probe := rows source forms
  let target := cover probe
  have targetMax : Maximal admissible target := full_maximal source forms onto
  let rest := (LinearMap.snd F F (F × F × F)).comp probe
  let b := (LinearMap.fst F F (F × F)).comp rest
  let tail := (LinearMap.snd F F (F × F)).comp rest
  let c := (LinearMap.fst F F F).comp tail
  let d := (LinearMap.snd F F F).comp tail
  let left := b+c
  let right := c+d
  obtain ⟨ex,hex⟩ := onto (0,1,0,0)
  change probe ex = _ at hex
  have hexleft : left ex = 1 := by change (probe ex).2.1 + (probe ex).2.2.1 = 1; rw [hex]; decide
  have nz : left ≠ 0 := by intro h; rw [h] at hexleft; exact zero_ne_one hexleft
  obtain ⟨src',forms',same⟩ := exists_uf_of_two_forms left right nz
  let r := rows src' forms'
  have eqr (v : K) : val4 (r v) = left v + right v + left v * right v := same v
  have mismatch : ex⁻¹ ∈ cover r ∧ ex⁻¹ ∉ target := by
    simp only [cover, target, Finset.mem_filter, Finset.mem_univ, true_and,inv_inv,not_not]
    rw [eqr,hexleft,hex]
    exact ⟨(zmod2_or_ne_zero _ _).mpr (Or.inl one_ne_zero),by decide⟩
  have hworks : admissible (cover r) := ⟨src',forms',fun z hz => (Finset.mem_filter.mp hz).2⟩
  obtain ⟨rival,hsub,hr⟩ := Finite.exists_le_maximal hworks
  have diff : target ≠ rival := fun h => mismatch.2 (h ▸ hsub mismatch.1)
  have lower := separates target rival targetMax hr diff
  let lost := (bank ∩ target) \ rival
  let invs := picked.image (fun x => x⁻¹)
  let fiber := Finset.univ.filter (fun z : K => probe z⁻¹ = (1,0,0,0))
  have hfiber : lost ∪ invs ⊆ fiber := by
    intro z hz
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hz with hl | hi
    · rcases Finset.mem_sdiff.mp hl with ⟨ht,hout⟩
      have hit := (Finset.mem_filter.mp (Finset.mem_inter.mp ht).2).2
      have miss : val4 (r z⁻¹) = 0 := by
        by_contra hne; exact hout (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩))
      rw [eqr] at miss
      have table : ∀ m : Rows, val4 m ≠ 0 →
        (m.2.1 + m.2.2.1) + (m.2.2.1 + m.2.2.2) + (m.2.1 + m.2.2.1)*(m.2.2.1+m.2.2.2) = 0 →
        m = (1,0,0,0) := by decide
      exact table _ hit miss
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
      rw [inv_inv]; exact hpick _ hx
  have disjoint : Disjoint lost invs := by
    apply Finset.disjoint_left.mpr
    intro z hz hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    exact (pick x hx).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1).1
  have upper := Finset.card_le_card hfiber
  rw [Finset.card_union_of_disjoint disjoint,show invs.card = picked.card from
    Finset.card_image_of_injective _ inv_injective,size,show fiber.card = _ from fiber_size probe onto (1,0,0,0)] at upper
  change _ < lost.card at lower
  omega

end PEqualNP.Outside.L_meta_60322

set_option maxHeartbeats 2500000 in
theorem PEqualNP.Outside.L_meta_60322 : (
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
  k % 2 = 1 → ∀ t : ℕ, 2*t+5 ≤ k →
    let delta : ℕ := 2^(k-4)
    let e := delta-1-t
    let robust := fun (U : Finset K) =>
      (0 : K) ∉ U ∧
      ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
        ∀ S : Finset K, maximal basis bit S →
          ∀ E : Finset K, E.card ≤ e → ∀ T : Finset K, (0 : K) ∉ T →
            (serves basis bit (((U ∩ S) \ E) ∪ T) ↔ T ⊆ S)
    ∀ U : Finset K, (0 : K) ∉ U →
      (robust U ↔ ∀ f : K →ₗ[F] F,
        Nat.card {w : K // f w = 1 ∧ w⁻¹ ∉ U} ≤ t)) := by
  classical
  intro nonlinear depths fits F K _ _ _ _ k serves maximal odd t room delta e robust bank nozero
  letI : Finite K := Module.finite_of_finite F
  letI : Fintype K := Fintype.ofFinite K
  have bridge (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (hb : bit ≠ 0)
      (sample : Finset K) (hz : 0 ∉ sample) : serves basis bit sample ↔
      PEqualNP.Outside.L_meta_60322.admissible sample := by
    have key := PEqualNP.Outside.L_meta_29768 K k basis bit hb odd 1 sample hz
    refine key.trans ⟨?_,?_⟩
    · rintro ⟨src,forms,good⟩
      exact ⟨src,forms,fun z hz => (PEqualNP.Outside.L_meta_60322.minorSum_one_iff (fun i j => forms i (z⁻¹ * src j))).mp (good z hz)⟩
    · rintro ⟨src,forms,good⟩
      exact ⟨src,forms,fun z hz => (PEqualNP.Outside.L_meta_60322.minorSum_one_iff (fun i j => forms i (z⁻¹ * src j))).mpr (good z hz)⟩
  have maxeq (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (hb : bit ≠ 0)
      (sample : Finset K) : maximal basis bit sample ↔ Maximal PEqualNP.Outside.L_meta_60322.admissible sample := by
    constructor
    · rintro ⟨hz,works,blocked⟩
      refine ⟨(bridge _ _ hb _ hz).mp works,?_⟩
      intro larger valid sub x hx
      by_contra outside
      have hzero := PEqualNP.Outside.L_meta_60322.certified valid
      have sub' : insert x sample ⊆ larger := Finset.insert_subset hx sub
      exact blocked x (fun he => hzero (he ▸ hx)) outside ((bridge _ _ hb _ (fun h => hzero (sub' h))).mpr
        (PEqualNP.Outside.L_meta_60322.hered sub' valid))
    · intro hmax
      have hz := PEqualNP.Outside.L_meta_60322.certified hmax.1
      refine ⟨hz,(bridge _ _ hb _ hz).mpr hmax.1,?_⟩
      intro x hx outside works
      have nz : 0 ∉ insert x sample := by simp [Ne.symm hx,hz]
      exact outside (hmax.2 ((bridge _ _ hb _ nz).mp works) (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))
  have translate (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (hb : bit ≠ 0)
      (stable : ∀ S : Finset K, maximal basis bit S → ∀ E : Finset K, E.card ≤ e → ∀ T : Finset K,
        (0 : K) ∉ T → (serves basis bit (((bank ∩ S) \ E) ∪ T) ↔ T ⊆ S)) :
      ∀ S R : Finset K, Maximal PEqualNP.Outside.L_meta_60322.admissible S →
        Maximal PEqualNP.Outside.L_meta_60322.admissible R → S ≠ R → e < ((bank ∩ S) \ R).card := by
    apply (PEqualNP.Outside.L_meta_60322.erosion _ PEqualNP.Outside.L_meta_60322.hered bank e).mp
    intro S hS E hE T
    by_cases hT : 0 ∈ T
    · exact ⟨fun h => (PEqualNP.Outside.L_meta_60322.certified h (Finset.mem_union_right _ hT)).elim,
        fun h => (PEqualNP.Outside.L_meta_60322.certified hS.1 (h hT)).elim⟩
    · have hz : 0 ∉ (((bank ∩ S) \ E) ∪ T) := by simp [nozero,hT]
      exact (bridge _ _ hb _ hz).symm.trans (stable S ((maxeq _ _ hb _).mpr hS) E hE T hT)
  constructor
  · intro result
    let basis := Module.finBasis F K
    let idx : Fin k := ⟨0,by omega⟩
    have hb : basis.coord idx ≠ 0 := by
      intro h
      have eq := LinearMap.congr_fun h (basis idx)
      simpa using eq
    apply PEqualNP.Outside.L_meta_60322.necessary odd bank t room
    exact translate basis _ hb (result.2 basis _ hb)
  · intro bound
    refine ⟨nozero,?_⟩
    intro basis bit hb S hmax E hE T hT
    have gaps : ∀ A B : Finset K, Maximal PEqualNP.Outside.L_meta_60322.admissible A →
        Maximal PEqualNP.Outside.L_meta_60322.admissible B → A ≠ B → e < ((bank ∩ A) \ B).card := by
      intro A B ha hbb diff
      obtain ⟨v,hv,hout⟩ : ∃ v ∈ A, v ∉ B := by
        by_contra! sub
        exact diff (le_antisymm sub (ha.2 hbb.1 sub))
      obtain ⟨src,forms,rfl⟩ := PEqualNP.Outside.L_meta_60322.maximal_cover ha
      obtain ⟨src',forms',rfl⟩ := PEqualNP.Outside.L_meta_60322.maximal_cover hbb
      have hit := (Finset.mem_filter.mp hv).2
      have miss : PEqualNP.Outside.L_meta_60322.val4 (PEqualNP.Outside.L_meta_60322.rows src' forms' v⁻¹) = 0 := by
        simpa only [PEqualNP.Outside.L_meta_60322.cover, Finset.mem_filter,Finset.mem_univ,true_and,not_not] using hout
      have count := PEqualNP.Outside.L_meta_60322.loss_bound (PEqualNP.Outside.L_meta_60322.rows src forms)
        (PEqualNP.Outside.L_meta_60322.rows src' forms') v⁻¹ hit miss bank t bound
      have pos := (k-4).lt_two_pow_self
      change 2^(k-4) ≤ _ at count
      change 2^(k-4)-1-t < _
      omega
    have stable := (PEqualNP.Outside.L_meta_60322.erosion _ PEqualNP.Outside.L_meta_60322.hered bank e).mpr gaps
    have hz : 0 ∉ (((bank ∩ S) \ E) ∪ T) := by simp [nozero,hT]
    exact (bridge _ _ hb _ hz).trans (stable S ((maxeq _ _ hb _).mp hmax) E hE T)
