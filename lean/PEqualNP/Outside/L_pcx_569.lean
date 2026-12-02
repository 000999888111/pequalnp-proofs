import PEqualNP.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Bertrand

namespace PEqualNP.Outside.L_pcx_569_aux

open scoped BigOperators

lemma mul_log_ge_two_sub_sqrt {x : ℝ} (hx : 0 ≤ x) :
    2 * x - 2 * Real.sqrt x ≤ x * Real.log x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hpos
    have hinv : 0 < (Real.sqrt x)⁻¹ := inv_pos.mpr hs
    have h1 : Real.log (Real.sqrt x)⁻¹ ≤ (Real.sqrt x)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos hinv
    rw [Real.log_inv, Real.log_sqrt hx] at h1
    have h2 : 2 - 2 * (Real.sqrt x)⁻¹ ≤ Real.log x := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hx
    have hsq : x * (Real.sqrt x)⁻¹ = Real.sqrt x := by
      have hne : Real.sqrt x ≠ 0 := ne_of_gt hs
      calc x * (Real.sqrt x)⁻¹ = (Real.sqrt x * Real.sqrt x) * (Real.sqrt x)⁻¹ := by
            rw [Real.mul_self_sqrt hx]
        _ = Real.sqrt x := by field_simp [hne]
    nlinarith

lemma hel_le_jsd_scalar {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 / 2 : ℝ) * (Real.sqrt a - Real.sqrt b) ^ 2 ≤
      a * Real.log (2 * a / (a + b)) + b * Real.log (2 * b / (a + b)) := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0; simp
  · have hpos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab)
    set m : ℝ := (a + b) / 2 with hm_def
    have hm : 0 < m := by positivity
    set x : ℝ := a / m with hx_def
    set y : ℝ := b / m with hy_def
    have hx : 0 ≤ x := div_nonneg ha (le_of_lt hm)
    have hy : 0 ≤ y := div_nonneg hb (le_of_lt hm)
    have hxy : x + y = 2 := by
      rw [hx_def, hy_def, hm_def]; field_simp [ne_of_gt hpos]
    have hxl : 2 * x - 2 * Real.sqrt x ≤ x * Real.log x := mul_log_ge_two_sub_sqrt hx
    have hyl : 2 * y - 2 * Real.sqrt y ≤ y * Real.log y := mul_log_ge_two_sub_sqrt hy
    have hsx : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hsy : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
    have hs2 : (Real.sqrt x + Real.sqrt y) ^ 2 ≤ 4 := by
      have h1 : (Real.sqrt x - Real.sqrt y) ^ 2 ≥ 0 := sq_nonneg _
      have h2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
      have h3 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
      nlinarith
    have hs_le : Real.sqrt x + Real.sqrt y ≤ 2 := by nlinarith
    have hmid : (1 / 2 : ℝ) * (Real.sqrt x - Real.sqrt y) ^ 2 ≤
        4 - 2 * (Real.sqrt x + Real.sqrt y) := by
      have h2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
      have h3 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
      nlinarith [sq_nonneg (Real.sqrt x + Real.sqrt y - 2)]
    have hmain : (1 / 2 : ℝ) * (Real.sqrt x - Real.sqrt y) ^ 2 ≤
        x * Real.log x + y * Real.log y := by linarith
    have hmul := mul_le_mul_of_nonneg_left hmain (le_of_lt hm)
    have hlhs : m * ((1 / 2 : ℝ) * (Real.sqrt x - Real.sqrt y) ^ 2) =
        (1 / 2 : ℝ) * (Real.sqrt a - Real.sqrt b) ^ 2 := by
      have hsm : Real.sqrt m ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm)
      have hsqx : Real.sqrt x = Real.sqrt a / Real.sqrt m := by
        rw [hx_def, Real.sqrt_div ha]
      have hsqy : Real.sqrt y = Real.sqrt b / Real.sqrt m := by
        rw [hy_def, Real.sqrt_div hb]
      rw [hsqx, hsqy]
      have hmsq : Real.sqrt m ^ 2 = m := Real.sq_sqrt (le_of_lt hm)
      field_simp [hsm]
      rw [hmsq]
    have hrhs : m * (x * Real.log x + y * Real.log y) =
        a * Real.log (2 * a / (a + b)) + b * Real.log (2 * b / (a + b)) := by
      have h1 : m * x = a := by rw [hx_def]; field_simp [ne_of_gt hm]
      have h2 : m * y = b := by rw [hy_def]; field_simp [ne_of_gt hm]
      have h3 : x = 2 * a / (a + b) := by rw [hx_def, hm_def]; field_simp [ne_of_gt hpos]
      have h4 : y = 2 * b / (a + b) := by rw [hy_def, hm_def]; field_simp [ne_of_gt hpos]
      calc m * (x * Real.log x + y * Real.log y)
          = (m * x) * Real.log x + (m * y) * Real.log y := by ring
        _ = a * Real.log (2 * a / (a + b)) + b * Real.log (2 * b / (a + b)) := by
            rw [h1, h2, h3, h4]
    linarith

lemma hel_ge_of_err {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι → ℝ) (out : ι → Bool)
    (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ i, 0 ≤ q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1)
    (he0 : ∑ i ∈ Finset.univ.filter (fun i => out i = true), p i ≤ 3 / 8)
    (he1 : ∑ i ∈ Finset.univ.filter (fun i => out i = false), q i ≤ 3 / 8) :
    (1 / 32 : ℝ) ≤ (1 / 2 : ℝ) * ∑ i, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 := by
  set S₁ := Finset.univ.filter (fun i => out i = true)
  set S₀ := Finset.univ.filter (fun i => out i = false)
  have hdisj : Disjoint S₁ S₀ := by
    rw [Finset.disjoint_filter]; intro i _ h1 h0; rw [h1] at h0; cases h0
  have hunion : S₁ ∪ S₀ = Finset.univ := by
    ext i; simp only [S₁, S₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases out i <;> simp
  set u : ℝ := ∑ i ∈ S₁, p i
  set v : ℝ := ∑ i ∈ S₀, q i
  have hu0 : 0 ≤ u := Finset.sum_nonneg (fun i _ => hp0 i)
  have hv0 : 0 ≤ v := Finset.sum_nonneg (fun i _ => hq0 i)
  have hp_split : u + ∑ i ∈ S₀, p i = 1 := by
    rw [← Finset.sum_union hdisj, hunion, hp1]
  have hq_split : (∑ i ∈ S₁, q i) + v = 1 := by
    rw [← Finset.sum_union hdisj, hunion, hq1]
  have hpS₀ : ∑ i ∈ S₀, p i = 1 - u := by linarith
  have hqS₁ : ∑ i ∈ S₁, q i = 1 - v := by linarith
  have hcs1 : (∑ i ∈ S₁, Real.sqrt (p i) * Real.sqrt (q i)) ^ 2 ≤ u * (1 - v) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S₁ (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (q i))
    simpa [Real.sq_sqrt (hp0 _), Real.sq_sqrt (hq0 _), u, hqS₁] using h
  have hcs0 : (∑ i ∈ S₀, Real.sqrt (p i) * Real.sqrt (q i)) ^ 2 ≤ (1 - u) * v := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S₀ (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (q i))
    simpa [Real.sq_sqrt (hp0 _), Real.sq_sqrt (hq0 _), hpS₀, v] using h
  set A : ℝ := ∑ i ∈ S₁, Real.sqrt (p i) * Real.sqrt (q i)
  set B : ℝ := ∑ i ∈ S₀, Real.sqrt (p i) * Real.sqrt (q i)
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hA_le : A ≤ Real.sqrt (u * (1 - v)) := by
    rw [← Real.sqrt_sq hA0]; exact Real.sqrt_le_sqrt hcs1
  have hB_le : B ≤ Real.sqrt ((1 - u) * v) := by
    rw [← Real.sqrt_sq hB0]; exact Real.sqrt_le_sqrt hcs0
  have hAB_sq : (A + B) ^ 2 ≤ 15 / 16 := by
    have h1 : (A + B) ^ 2 ≤ (Real.sqrt (u * (1 - v)) + Real.sqrt ((1 - u) * v)) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (u * (1 - v)), Real.sqrt_nonneg ((1 - u) * v)]
    have huv1 : 0 ≤ u * (1 - v) := by nlinarith
    have huv2 : 0 ≤ (1 - u) * v := by nlinarith
    have hprod : Real.sqrt (u * (1 - v)) * Real.sqrt ((1 - u) * v) ≤ 15 / 64 := by
      rw [← Real.sqrt_mul huv1]
      have hle : u * (1 - v) * ((1 - u) * v) ≤ (15 / 64 : ℝ) ^ 2 := by
        have h1u : u * (1 - u) ≤ 15 / 64 := by nlinarith
        have h1v : v * (1 - v) ≤ 15 / 64 := by nlinarith
        have hv1v : 0 ≤ v * (1 - v) := by nlinarith
        calc u * (1 - v) * ((1 - u) * v) = (u * (1 - u)) * (v * (1 - v)) := by ring
          _ ≤ (15 / 64) * (15 / 64) := mul_le_mul h1u h1v hv1v (by norm_num)
          _ = (15 / 64 : ℝ) ^ 2 := by ring
      calc Real.sqrt (u * (1 - v) * ((1 - u) * v))
          ≤ Real.sqrt ((15 / 64 : ℝ) ^ 2) := Real.sqrt_le_sqrt hle
        _ = 15 / 64 := Real.sqrt_sq (by norm_num)
    have hsum : u * (1 - v) + (1 - u) * v ≤ 30 / 64 := by nlinarith
    calc (A + B) ^ 2
        ≤ (Real.sqrt (u * (1 - v)) + Real.sqrt ((1 - u) * v)) ^ 2 := h1
      _ = Real.sqrt (u * (1 - v)) ^ 2 + Real.sqrt ((1 - u) * v) ^ 2 +
          2 * (Real.sqrt (u * (1 - v)) * Real.sqrt ((1 - u) * v)) := by ring
      _ = u * (1 - v) + (1 - u) * v +
          2 * (Real.sqrt (u * (1 - v)) * Real.sqrt ((1 - u) * v)) := by
            rw [Real.sq_sqrt huv1, Real.sq_sqrt huv2]
      _ ≤ 30 / 64 + 2 * (15 / 64) := by linarith
      _ = 15 / 16 := by norm_num
  have hAB_le : A + B ≤ 31 / 32 := by nlinarith
  have hhel_eq : (1 / 2 : ℝ) * ∑ i, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 = 1 - (A + B) := by
    have hsum_all : ∑ i, Real.sqrt (p i) * Real.sqrt (q i) = A + B := by
      rw [← hunion, Finset.sum_union hdisj]
    have hsq : ∀ i, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 =
        p i + q i - 2 * (Real.sqrt (p i) * Real.sqrt (q i)) := by
      intro i
      have hp' := Real.sq_sqrt (hp0 i)
      have hq' := Real.sq_sqrt (hq0 i)
      nlinarith
    simp_rw [hsq]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp1, hq1, hsum_all]
    ring
  linarith

lemma card_log_le_sum_marginal_entropy {m : ℕ} (S : Finset (Fin m → Bool)) (hS : S.Nonempty) :
    Real.log (S.card : ℝ) +
      ∑ j : Fin m, ∑ b : Bool,
        ((S.filter (fun u => u j = b)).card : ℝ) / (S.card : ℝ) *
          Real.log (((S.filter (fun u => u j = b)).card : ℝ) / (S.card : ℝ)) ≤ 0 := by
  have hNpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hNne : (S.card : ℝ) ≠ 0 := ne_of_gt hNpos
  set q : Fin m → Bool → ℝ := fun j b => ((S.filter (fun u => u j = b)).card : ℝ) / (S.card : ℝ)
  have hq_nonneg : ∀ j b, 0 ≤ q j b := fun j b => by positivity
  have hq_sum : ∀ j, ∑ b : Bool, q j b = 1 := by
    intro j
    simp only [q, ← Finset.sum_div]
    rw [div_eq_one_iff_eq hNne]
    norm_cast
    have h1 : S.filter (fun u => u j = true) ∪ S.filter (fun u => u j = false) = S := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter]
      cases u j <;> simp
    have h2 : Disjoint (S.filter (fun u => u j = true)) (S.filter (fun u => u j = false)) := by
      rw [Finset.disjoint_filter]; intro u _ ht hf; rw [ht] at hf; cases hf
    have h3 : (S.filter (fun u => u j = true)).card + (S.filter (fun u => u j = false)).card = S.card := by
      rw [← Finset.card_union_of_disjoint h2, h1]
    rw [Fintype.sum_bool]
    exact h3
  set Q : (Fin m → Bool) → ℝ := fun u => ∏ j : Fin m, q j (u j)
  have hQ_sum_univ : ∑ u : Fin m → Bool, Q u = 1 := by
    have h := (Fintype.prod_sum q).symm
    simp only [Q]
    rw [h]
    exact Finset.prod_eq_one (fun j _ => hq_sum j)
  have hQ_nonneg : ∀ u, 0 ≤ Q u := fun u => Finset.prod_nonneg (fun j _ => hq_nonneg j (u j))
  have hQ_sum_S : ∑ u ∈ S, Q u ≤ 1 := by
    rw [← hQ_sum_univ]
    exact Finset.sum_le_univ_sum_of_nonneg hQ_nonneg
  have hQ_pos : ∀ u ∈ S, 0 < Q u := by
    intro u hu
    apply Finset.prod_pos
    intro j _
    apply div_pos _ hNpos
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩)
  have hlog_sum : ∑ u ∈ S, Real.log ((S.card : ℝ) * Q u) ≤ 0 := by
    calc ∑ u ∈ S, Real.log ((S.card : ℝ) * Q u)
        ≤ ∑ u ∈ S, ((S.card : ℝ) * Q u - 1) := by
          apply Finset.sum_le_sum; intro u hu
          exact Real.log_le_sub_one_of_pos (mul_pos hNpos (hQ_pos u hu))
      _ = (S.card : ℝ) * (∑ u ∈ S, Q u) - (S.card : ℝ) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (S.card : ℝ) * 1 - (S.card : ℝ) := by nlinarith
      _ = 0 := by ring
  have hlog_expand : ∑ u ∈ S, Real.log ((S.card : ℝ) * Q u) =
      (S.card : ℝ) * (Real.log (S.card : ℝ) +
        ∑ j : Fin m, ∑ b : Bool, q j b * Real.log (q j b)) := by
    have hu_eq : ∀ u ∈ S, Real.log ((S.card : ℝ) * Q u) =
        Real.log (S.card : ℝ) + ∑ j : Fin m, Real.log (q j (u j)) := by
      intro u hu
      have hqpos : ∀ j, q j (u j) ≠ 0 := fun j =>
        ne_of_gt (div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩)) hNpos)
      rw [Real.log_mul hNne (ne_of_gt (hQ_pos u hu)), Real.log_prod (fun j _ => hqpos j)]
    rw [Finset.sum_congr rfl hu_eq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin m, ∑ u ∈ S, Real.log (q j (u j)) =
        (S.card : ℝ) * ∑ b : Bool, q j b * Real.log (q j b) := by
      intro j
      have hpart : S = S.filter (fun u => u j = false) ∪ S.filter (fun u => u j = true) := by
        ext u; simp only [Finset.mem_union, Finset.mem_filter]; cases u j <;> simp
      have hdisj : Disjoint (S.filter (fun u => u j = false)) (S.filter (fun u => u j = true)) := by
        rw [Finset.disjoint_filter]; intro u _ hf ht; rw [hf] at ht; cases ht
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj]
      have hF : ∑ u ∈ S.filter (fun u => u j = false), Real.log (q j (u j)) =
          ((S.filter (fun u => u j = false)).card : ℝ) * Real.log (q j false) := by
        rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2])]
        simp [Finset.sum_const, nsmul_eq_mul]
      have hT : ∑ u ∈ S.filter (fun u => u j = true), Real.log (q j (u j)) =
          ((S.filter (fun u => u j = true)).card : ℝ) * Real.log (q j true) := by
        rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2])]
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hF, hT, Fintype.sum_bool]
      simp only [q]
      field_simp [hNne]
      ring
    simp_rw [hinner, ← Finset.mul_sum]
    ring
  rw [hlog_expand] at hlog_sum
  nlinarith

lemma sum_coord_info_le_log_card {m : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (f : (Fin m → Bool) → T) :
    (∑ j : Fin m, (1 / 2 : ℝ) * ∑ τ : T,
      (let p0 : ℝ := ((Finset.univ.filter (fun u : Fin m → Bool => u j = false ∧ f u = τ)).card : ℝ) / (2 ^ (m - 1) : ℝ)
       let p1 : ℝ := ((Finset.univ.filter (fun u : Fin m → Bool => u j = true ∧ f u = τ)).card : ℝ) / (2 ^ (m - 1) : ℝ)
       p0 * Real.log (2 * p0 / (p0 + p1)) + p1 * Real.log (2 * p1 / (p0 + p1))))
    ≤ Real.log (Fintype.card T : ℝ) := by
  by_cases hm : m = 0
  · subst hm
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hT : 1 ≤ Fintype.card T := Fintype.card_pos_iff.mpr ⟨f Fin.elim0⟩
    exact Real.log_nonneg (by exact_mod_cast hT)
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2m1 : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
  have h2eq : (2 : ℝ) * (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel hm1]
  set S : T → Finset (Fin m → Bool) := fun τ => Finset.univ.filter (fun u => f u = τ)
  have hterm : ∀ (j : Fin m) (τ : T),
      (1 / 2 : ℝ) *
        (let p0 : ℝ := ((Finset.univ.filter (fun u : Fin m → Bool => u j = false ∧ f u = τ)).card : ℝ) / (2 ^ (m - 1) : ℝ)
         let p1 : ℝ := ((Finset.univ.filter (fun u : Fin m → Bool => u j = true ∧ f u = τ)).card : ℝ) / (2 ^ (m - 1) : ℝ)
         p0 * Real.log (2 * p0 / (p0 + p1)) + p1 * Real.log (2 * p1 / (p0 + p1))) =
      if (S τ).Nonempty then
        ((S τ).card : ℝ) / (2 ^ m : ℝ) *
          (Real.log 2 + ∑ b : Bool,
            (((S τ).filter (fun u => u j = b)).card : ℝ) / ((S τ).card : ℝ) *
              Real.log ((((S τ).filter (fun u => u j = b)).card : ℝ) / ((S τ).card : ℝ)))
      else 0 := by
    intro j τ
    dsimp only
    set n0 : ℕ := ((S τ).filter (fun u => u j = false)).card
    set n1 : ℕ := ((S τ).filter (fun u => u j = true)).card
    have hn0_eq : (Finset.univ.filter (fun u : Fin m → Bool => u j = false ∧ f u = τ)).card = n0 := by
      congr 1; ext u; simp [S, and_comm]
    have hn1_eq : (Finset.univ.filter (fun u : Fin m → Bool => u j = true ∧ f u = τ)).card = n1 := by
      congr 1; ext u; simp [S, and_comm]
    have hsum_n : n0 + n1 = (S τ).card := by
      have hu : (S τ).filter (fun u => u j = false) ∪ (S τ).filter (fun u => u j = true) = S τ := by
        ext u; simp only [Finset.mem_union, Finset.mem_filter]; cases u j <;> simp
      have hd : Disjoint ((S τ).filter (fun u => u j = false)) ((S τ).filter (fun u => u j = true)) := by
        rw [Finset.disjoint_filter]; intro u _ h0 h1; rw [h0] at h1; cases h1
      rw [← Finset.card_union_of_disjoint hd, hu]
    rw [hn0_eq, hn1_eq]
    by_cases hne : (S τ).Nonempty
    · simp only [hne, ↓reduceIte]
      have hNpos : (0 : ℝ) < (S τ).card := Nat.cast_pos.mpr hne.card_pos
      have hNne : ((S τ).card : ℝ) ≠ 0 := ne_of_gt hNpos
      have hsum_r : (n0 : ℝ) + (n1 : ℝ) = ((S τ).card : ℝ) := by exact_mod_cast hsum_n
      have hratio0 : 2 * ((n0 : ℝ) / (2 ^ (m - 1) : ℝ)) /
          ((n0 : ℝ) / (2 ^ (m - 1) : ℝ) + (n1 : ℝ) / (2 ^ (m - 1) : ℝ)) =
          2 * ((n0 : ℝ) / ((S τ).card : ℝ)) := by
        rw [← add_div, hsum_r]
        field_simp [ne_of_gt h2m1, hNne]
      have hratio1 : 2 * ((n1 : ℝ) / (2 ^ (m - 1) : ℝ)) /
          ((n0 : ℝ) / (2 ^ (m - 1) : ℝ) + (n1 : ℝ) / (2 ^ (m - 1) : ℝ)) =
          2 * ((n1 : ℝ) / ((S τ).card : ℝ)) := by
        rw [← add_div, hsum_r]
        field_simp [ne_of_gt h2m1, hNne]
      rw [hratio0, hratio1, Fintype.sum_bool]
      have hlog0 : (n0 : ℝ) * Real.log (2 * ((n0 : ℝ) / ((S τ).card : ℝ))) =
          (n0 : ℝ) * Real.log 2 + (n0 : ℝ) * Real.log ((n0 : ℝ) / ((S τ).card : ℝ)) := by
        by_cases h0 : n0 = 0
        · simp [h0]
        · rw [Real.log_mul (by norm_num) (div_ne_zero (Nat.cast_ne_zero.mpr h0) hNne)]; ring
      have hlog1 : (n1 : ℝ) * Real.log (2 * ((n1 : ℝ) / ((S τ).card : ℝ))) =
          (n1 : ℝ) * Real.log 2 + (n1 : ℝ) * Real.log ((n1 : ℝ) / ((S τ).card : ℝ)) := by
        by_cases h1 : n1 = 0
        · simp [h1]
        · rw [Real.log_mul (by norm_num) (div_ne_zero (Nat.cast_ne_zero.mpr h1) hNne)]; ring
      have hmul_eq : (1 / 2 : ℝ) * ((n0 : ℝ) / (2 ^ (m - 1) : ℝ) * Real.log (2 * ((n0 : ℝ) / ((S τ).card : ℝ))) +
          (n1 : ℝ) / (2 ^ (m - 1) : ℝ) * Real.log (2 * ((n1 : ℝ) / ((S τ).card : ℝ)))) =
          ((n0 : ℝ) * Real.log (2 * ((n0 : ℝ) / ((S τ).card : ℝ))) +
           (n1 : ℝ) * Real.log (2 * ((n1 : ℝ) / ((S τ).card : ℝ)))) / (2 ^ m : ℝ) := by
        rw [← h2eq]; ring
      rw [hmul_eq, hlog0, hlog1]
      have hpart : (n0 : ℝ) * Real.log 2 + (n0 : ℝ) * Real.log ((n0 : ℝ) / ((S τ).card : ℝ)) +
          ((n1 : ℝ) * Real.log 2 + (n1 : ℝ) * Real.log ((n1 : ℝ) / ((S τ).card : ℝ))) =
          ((S τ).card : ℝ) * (Real.log 2 +
            ((n1 : ℝ) / ((S τ).card : ℝ) * Real.log ((n1 : ℝ) / ((S τ).card : ℝ)) +
             (n0 : ℝ) / ((S τ).card : ℝ) * Real.log ((n0 : ℝ) / ((S τ).card : ℝ)))) := by
        field_simp [hNne]
        rw [← hsum_r]
        ring
      rw [hpart]
      ring
    · simp only [hne, ↓reduceIte]
      have hc0 : (S τ).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      have hn0 : n0 = 0 := by omega
      have hn1 : n1 = 0 := by omega
      simp [hn0, hn1]
  simp_rw [Finset.mul_sum, hterm]
  rw [Finset.sum_comm]
  have htau : ∀ τ : T,
      ∑ j : Fin m, (if (S τ).Nonempty then
        ((S τ).card : ℝ) / (2 ^ m : ℝ) *
          (Real.log 2 + ∑ b : Bool,
            (((S τ).filter (fun u => u j = b)).card : ℝ) / ((S τ).card : ℝ) *
              Real.log ((((S τ).filter (fun u => u j = b)).card : ℝ) / ((S τ).card : ℝ)))
        else 0) ≤
      if (S τ).Nonempty then
        ((S τ).card : ℝ) / (2 ^ m : ℝ) * Real.log ((2 ^ m : ℝ) / ((S τ).card : ℝ))
      else 0 := by
    intro τ
    by_cases hne : (S τ).Nonempty
    · simp only [hne, ↓reduceIte]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hsub := card_log_le_sum_marginal_entropy (S τ) hne
      have hlog_div : Real.log ((2 ^ m : ℝ) / ((S τ).card : ℝ)) =
          (m : ℝ) * Real.log 2 - Real.log ((S τ).card : ℝ) := by
        rw [Real.log_div (ne_of_gt h2m) (Nat.cast_ne_zero.mpr (ne_of_gt hne.card_pos)), Real.log_pow]
      rw [hlog_div]
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · simp [hne]
  have hstep1 := Finset.sum_le_sum (s := Finset.univ) (fun τ _ => htau τ)
  have hTpos : (0 : ℝ) < Fintype.card T := by
    have : Nonempty T := ⟨f (fun _ => false)⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hp_sum : ∑ τ : T, ((S τ).card : ℝ) / (2 ^ m : ℝ) = 1 := by
    rw [← Finset.sum_div, div_eq_one_iff_eq (ne_of_gt h2m)]
    have hcard : ∑ τ : T, (S τ).card = Fintype.card (Fin m → Bool) := by
      simpa [S] using (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (f := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    have h2 : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
    exact_mod_cast hcard.trans h2
  have hstep2 : ∑ τ : T, (if (S τ).Nonempty then
      ((S τ).card : ℝ) / (2 ^ m : ℝ) * Real.log ((2 ^ m : ℝ) / ((S τ).card : ℝ)) else 0) ≤
      Real.log (Fintype.card T : ℝ) := by
    have hdiff : ∑ τ : T, (if (S τ).Nonempty then
        ((S τ).card : ℝ) / (2 ^ m : ℝ) *
          Real.log ((2 ^ m : ℝ) / ((Fintype.card T : ℝ) * ((S τ).card : ℝ))) else 0) ≤ 0 := by
      calc ∑ τ : T, (if (S τ).Nonempty then
            ((S τ).card : ℝ) / (2 ^ m : ℝ) *
              Real.log ((2 ^ m : ℝ) / ((Fintype.card T : ℝ) * ((S τ).card : ℝ))) else 0)
          ≤ ∑ τ : T, (if (S τ).Nonempty then
            ((S τ).card : ℝ) / (2 ^ m : ℝ) *
              ((2 ^ m : ℝ) / ((Fintype.card T : ℝ) * ((S τ).card : ℝ)) - 1) else 0) := by
            apply Finset.sum_le_sum; intro τ _
            by_cases hne : (S τ).Nonempty
            · simp only [hne, ↓reduceIte]
              have hNpos : (0 : ℝ) < (S τ).card := Nat.cast_pos.mpr hne.card_pos
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact Real.log_le_sub_one_of_pos (by positivity)
            · simp [hne]
        _ ≤ ∑ τ : T, (1 / (Fintype.card T : ℝ) - ((S τ).card : ℝ) / (2 ^ m : ℝ)) := by
            apply Finset.sum_le_sum; intro τ _
            by_cases hne : (S τ).Nonempty
            · simp only [hne, ↓reduceIte]
              have hNne : ((S τ).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hne.card_pos)
              have hTne : (Fintype.card T : ℝ) ≠ 0 := ne_of_gt hTpos
              have h2ne : (2 ^ m : ℝ) ≠ 0 := ne_of_gt h2m
              have heq : ((S τ).card : ℝ) / (2 ^ m : ℝ) *
                  ((2 ^ m : ℝ) / ((Fintype.card T : ℝ) * ((S τ).card : ℝ)) - 1) =
                  1 / (Fintype.card T : ℝ) - ((S τ).card : ℝ) / (2 ^ m : ℝ) := by
                field_simp [hNne, hTne, h2ne]
              linarith
            · have hc0 : (S τ).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
              simp only [hne, ↓reduceIte, hc0, Nat.cast_zero, zero_div, sub_zero]
              positivity
        _ = 1 - 1 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp_sum]
            rw [mul_one_div_cancel (ne_of_gt hTpos)]
        _ = 0 := sub_self 1
    have hsplit : ∑ τ : T, (if (S τ).Nonempty then
        ((S τ).card : ℝ) / (2 ^ m : ℝ) *
          Real.log ((2 ^ m : ℝ) / ((Fintype.card T : ℝ) * ((S τ).card : ℝ))) else 0) =
        (∑ τ : T, (if (S τ).Nonempty then
          ((S τ).card : ℝ) / (2 ^ m : ℝ) * Real.log ((2 ^ m : ℝ) / ((S τ).card : ℝ)) else 0)) -
        Real.log (Fintype.card T : ℝ) := by
      have hterm2 : ∀ τ : T, (if (S τ).Nonempty then
          ((S τ).card : ℝ) / (2 ^ m : ℝ) *
            Real.log ((2 ^ m : ℝ) / ((Fintype.card T : ℝ) * ((S τ).card : ℝ))) else 0) =
          (if (S τ).Nonempty then
            ((S τ).card : ℝ) / (2 ^ m : ℝ) * Real.log ((2 ^ m : ℝ) / ((S τ).card : ℝ)) else 0) -
          ((S τ).card : ℝ) / (2 ^ m : ℝ) * Real.log (Fintype.card T : ℝ) := by
        intro τ
        by_cases hne : (S τ).Nonempty
        · simp only [hne, ↓reduceIte]
          have hNne : ((S τ).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hne.card_pos)
          have hTne : (Fintype.card T : ℝ) ≠ 0 := ne_of_gt hTpos
          have h2ne : (2 ^ m : ℝ) ≠ 0 := ne_of_gt h2m
          have hdiv : (2 ^ m : ℝ) / ((Fintype.card T : ℝ) * ((S τ).card : ℝ)) =
              ((2 ^ m : ℝ) / ((S τ).card : ℝ)) / (Fintype.card T : ℝ) := by
            field_simp [hNne, hTne, h2ne]
          rw [hdiv, Real.log_div (div_ne_zero h2ne hNne) hTne]
          ring
        · have hc0 : (S τ).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
          simp [hne, hc0]
      simp_rw [hterm2]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    linarith
  exact hstep1.trans hstep2

def mkX {m : ℕ} (Z U : Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter (fun i => Z i = true ∧ U i = true)

def mkY {m : ℕ} (Z U : Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter (fun i => Z i = false ∧ U i = true)

def mkX_at {m : ℕ} (Z : Fin m → Bool) (j : Fin m) (u : Bool) (U : Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter (fun i => if i = j then u = true else Z i = true ∧ U i = true)

def mkY_at {m : ℕ} (Z : Fin m → Bool) (j : Fin m) (v : Bool) (U : Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter (fun i => if i = j then v = true else Z i = false ∧ U i = true)

lemma disjoint_mkX_mkY_at {m : ℕ} (Z : Fin m → Bool) (j : Fin m) (u v : Bool)
    (huv : u = false ∨ v = false) (U : Fin m → Bool) :
    Disjoint (mkX_at Z j u U) (mkY_at Z j v U) := by
  unfold mkX_at mkY_at
  rw [Finset.disjoint_filter]
  intro i _ hx hy
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte] at hx hy
    rcases huv with rfl | rfl <;> simp at hx hy
  · simp only [hij, ↓reduceIte] at hx hy
    rw [hx.1] at hy
    cases hy.1

lemma not_disjoint_mkX_mkY_at_tt {m : ℕ} (Z : Fin m → Bool) (j : Fin m) (U : Fin m → Bool) :
    ¬ Disjoint (mkX_at Z j true U) (mkY_at Z j true U) := by
  intro hd
  have hx : j ∈ mkX_at Z j true U := by simp [mkX_at]
  have hy : j ∈ mkY_at Z j true U := by simp [mkY_at]
  exact Finset.disjoint_left.mp hd hx hy

lemma cut_and_paste_count {m : ℕ} {T : Type*} [DecidableEq T]
    (prot : Finset (Fin m) → Finset (Fin m) → T)
    (hrect : ∀ X Y X' Y', prot X Y = prot X' Y' → prot X Y' = prot X Y)
    (Z : Fin m → Bool) (j : Fin m) (τ : T) :
    let cnt (u v : Bool) := (Finset.univ.filter (fun U : Fin m → Bool =>
      U j = false ∧ prot (mkX_at Z j u U) (mkY_at Z j v U) = τ)).card
    cnt false false * cnt true true = cnt false true * cnt true false := by
  dsimp only
  set SA : Bool → Finset (Finset (Fin m)) := fun u =>
    (Finset.univ.filter (fun i : Fin m => i ≠ j ∧ Z i = true)).powerset.filter
      (fun A => ∃ Y, prot (if u = true then insert j A else A) Y = τ)
  set SB : Bool → Finset (Finset (Fin m)) := fun v =>
    (Finset.univ.filter (fun i : Fin m => i ≠ j ∧ Z i = false)).powerset.filter
      (fun B => ∃ X, prot X (if v = true then insert j B else B) = τ)
  have hcnt : ∀ u v : Bool,
      (Finset.univ.filter (fun U : Fin m → Bool =>
        U j = false ∧ prot (mkX_at Z j u U) (mkY_at Z j v U) = τ)).card =
      (SA u).card * (SB v).card := by
    intro u v
    rw [← Finset.card_product]
    apply Finset.card_bij (fun U _ =>
      (Finset.univ.filter (fun i => i ≠ j ∧ Z i = true ∧ U i = true),
       Finset.univ.filter (fun i => i ≠ j ∧ Z i = false ∧ U i = true)))
    · intro U hU
      rcases Finset.mem_filter.mp hU with ⟨_, hUj, hprot⟩
      have hXeq : mkX_at Z j u U = if u = true then
          insert j (Finset.univ.filter (fun i => i ≠ j ∧ Z i = true ∧ U i = true))
          else Finset.univ.filter (fun i => i ≠ j ∧ Z i = true ∧ U i = true) := by
        ext i; by_cases hij : i = j <;> cases u <;> simp [mkX_at, hij]
      have hYeq : mkY_at Z j v U = if v = true then
          insert j (Finset.univ.filter (fun i => i ≠ j ∧ Z i = false ∧ U i = true))
          else Finset.univ.filter (fun i => i ≠ j ∧ Z i = false ∧ U i = true) := by
        ext i; by_cases hij : i = j <;> cases v <;> simp [mkY_at, hij]
      rw [Finset.mem_product]
      constructor
      · rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨fun i hi => by simpa using ⟨(Finset.mem_filter.mp hi).2.1, (Finset.mem_filter.mp hi).2.2.1⟩, ?_⟩
        exact ⟨mkY_at Z j v U, by rw [← hXeq]; exact hprot⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨fun i hi => by simpa using ⟨(Finset.mem_filter.mp hi).2.1, (Finset.mem_filter.mp hi).2.2.1⟩, ?_⟩
        exact ⟨mkX_at Z j u U, by rw [← hYeq]; exact hprot⟩
    · intro U₁ hU₁ U₂ hU₂ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      funext i
      by_cases hij : i = j
      · subst hij
        rw [(Finset.mem_filter.mp hU₁).2.1, (Finset.mem_filter.mp hU₂).2.1]
      · cases hZi : Z i
        · have hi := Finset.ext_iff.mp h2 i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hZi] at hi
          cases h1i : U₁ i <;> cases h2i : U₂ i <;> simp_all
        · have hi := Finset.ext_iff.mp h1 i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hZi] at hi
          cases h1i : U₁ i <;> cases h2i : U₂ i <;> simp_all
    · rintro ⟨A, B⟩ hAB
      rw [Finset.mem_product] at hAB
      rcases Finset.mem_filter.mp hAB.1 with ⟨hApow, Y₀, hYA⟩
      rcases Finset.mem_filter.mp hAB.2 with ⟨hBpow, X₀, hXB⟩
      rw [Finset.mem_powerset] at hApow hBpow
      let U : Fin m → Bool := fun i => decide (i ∈ A ∨ i ∈ B)
      refine ⟨U, ?_, ?_⟩
      · have hUj : U j = false := by
          simp only [U, decide_eq_false_iff_not, not_or]
          constructor
          · intro hj; exact (Finset.mem_filter.mp (hApow hj)).2.1 rfl
          · intro hj; exact (Finset.mem_filter.mp (hBpow hj)).2.1 rfl
        have hXeq : mkX_at Z j u U = if u = true then insert j A else A := by
          ext i; by_cases hij : i = j
          · subst hij
            have hnjA : i ∉ A := fun h => (Finset.mem_filter.mp (hApow h)).2.1 rfl
            cases u <;> simp [mkX_at, hnjA]
          · have hmem : (Z i = true ∧ U i = true) ↔ i ∈ A := by
              constructor
              · rintro ⟨hZi, hUi⟩
                simp only [U, decide_eq_true_eq] at hUi
                rcases hUi with hA | hB
                · exact hA
                · exfalso; have := (Finset.mem_filter.mp (hBpow hB)).2.2; rw [hZi] at this; cases this
              · intro hA
                exact ⟨(Finset.mem_filter.mp (hApow hA)).2.2, by simp [U, hA]⟩
            cases u <;> simp [mkX_at, hij, hmem]
        have hYeq : mkY_at Z j v U = if v = true then insert j B else B := by
          ext i; by_cases hij : i = j
          · subst hij
            have hnjB : i ∉ B := fun h => (Finset.mem_filter.mp (hBpow h)).2.1 rfl
            cases v <;> simp [mkY_at, hnjB]
          · have hmem : (Z i = false ∧ U i = true) ↔ i ∈ B := by
              constructor
              · rintro ⟨hZi, hUi⟩
                simp only [U, decide_eq_true_eq] at hUi
                rcases hUi with hA | hB
                · exfalso; have := (Finset.mem_filter.mp (hApow hA)).2.2; rw [hZi] at this; cases this
                · exact hB
              · intro hB
                exact ⟨(Finset.mem_filter.mp (hBpow hB)).2.2, by simp [U, hB]⟩
            cases v <;> simp [mkY_at, hij, hmem]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hUj, ?_⟩
        rw [hXeq, hYeq]
        have hEq := hrect (if u = true then insert j A else A) Y₀ X₀ (if v = true then insert j B else B) (hYA.trans hXB.symm)
        exact hEq.trans hYA
      · apply Prod.ext
        · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, U, decide_eq_true_eq]
          constructor
          · rintro ⟨_, hZi, hA | hB⟩
            · exact hA
            · exfalso; have := (Finset.mem_filter.mp (hBpow hB)).2.2; rw [hZi] at this; cases this
          · intro hA
            have := (Finset.mem_filter.mp (hApow hA)).2
            exact ⟨this.1, this.2, Or.inl hA⟩
        · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, U, decide_eq_true_eq]
          constructor
          · rintro ⟨_, hZi, hA | hB⟩
            · exfalso; have := (Finset.mem_filter.mp (hApow hA)).2.2; rw [hZi] at this; cases this
            · exact hB
          · intro hB
            have := (Finset.mem_filter.mp (hBpow hB)).2
            exact ⟨this.1, this.2, Or.inr hB⟩
  rw [hcnt false false, hcnt true true, hcnt false true, hcnt true false]
  ring

theorem disj_protocol_lower {m K : ℕ} {Ω T : Type*}
    [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    [Fintype T] [DecidableEq T] [Nonempty T]
    (prot : Ω → Finset (Fin m) → Finset (Fin m) → T)
    (out : Ω → T → Bool)
    (hrect : ∀ ω X Y X' Y', prot ω X Y = prot ω X' Y' → prot ω X Y' = prot ω X Y)
    (herr0 : ∀ X Y, Disjoint X Y →
      8 * (Finset.univ.filter (fun ω => out ω (prot ω X Y) = true)).card ≤ 3 * Fintype.card Ω)
    (herr1 : ∀ X Y, ¬ Disjoint X Y →
      8 * (Finset.univ.filter (fun ω => out ω (prot ω X Y) = false)).card ≤ 3 * Fintype.card Ω)
    (hcard : Fintype.card T ≤ 2 ^ K) :
    m ≤ 256 * K := by
  by_cases hm : m = 0
  · subst hm; exact Nat.zero_le _
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
  have hΩpos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hΩne : (Fintype.card Ω : ℝ) ≠ 0 := ne_of_gt hΩpos
  have h2m1pos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
  have h2m1ne : ((2 : ℝ) ^ (m - 1)) ≠ 0 := ne_of_gt h2m1pos
  have hdenpos : (0 : ℝ) < (Fintype.card Ω : ℝ) * (2 : ℝ) ^ (m - 1) := mul_pos hΩpos h2m1pos
  have hUhalf : ∀ j : Fin m, (Finset.univ.filter (fun U : Fin m → Bool => U j = false)).card = 2 ^ (m - 1) := by
    intro j
    have hbij : (Finset.univ.filter (fun U : Fin m → Bool => U j = false)).card =
        (Finset.univ.filter (fun U : Fin m → Bool => U j = true)).card := by
      apply Finset.card_bij (fun U _ => Function.update U j true)
      · intro U hU; simp [Finset.mem_filter]
      · intro U₁ hU₁ U₂ hU₂ heq
        funext i
        by_cases hij : i = j
        · subst hij; rw [(Finset.mem_filter.mp hU₁).2, (Finset.mem_filter.mp hU₂).2]
        · have := congr_fun heq i; simpa [Function.update, hij] using this
      · intro U hU
        refine ⟨Function.update U j false, by simp [Finset.mem_filter], ?_⟩
        funext i; by_cases hij : i = j
        · subst hij; simp [(Finset.mem_filter.mp hU).2]
        · simp [Function.update, hij]
    have hsum : (Finset.univ.filter (fun U : Fin m → Bool => U j = false)).card +
        (Finset.univ.filter (fun U : Fin m → Bool => U j = true)).card = 2 ^ m := by
      have hu : Finset.univ.filter (fun U : Fin m → Bool => U j = false) ∪
          Finset.univ.filter (fun U : Fin m → Bool => U j = true) = Finset.univ := by
        ext U; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases U j <;> simp
      have hd : Disjoint (Finset.univ.filter (fun U : Fin m → Bool => U j = false))
          (Finset.univ.filter (fun U : Fin m → Bool => U j = true)) := by
        rw [Finset.disjoint_filter]; intro U _ h0 h1; rw [h0] at h1; cases h1
      rw [← Finset.card_union_of_disjoint hd, hu]
      simp
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm1]
    omega
  set Q : (Fin m → Bool) → Fin m → Bool → Bool → Ω × T → ℝ := fun Z j u v ωτ =>
    ((Finset.univ.filter (fun U : Fin m → Bool =>
      U j = false ∧ prot ωτ.1 (mkX_at Z j u U) (mkY_at Z j v U) = ωτ.2)).card : ℝ) /
      ((Fintype.card Ω : ℝ) * (2 ^ (m - 1) : ℝ))
  have hQ_nonneg : ∀ Z j u v ωτ, 0 ≤ Q Z j u v ωτ := fun _ _ _ _ _ => by positivity
  have hQ_sum : ∀ Z j u v, ∑ ωτ : Ω × T, Q Z j u v ωτ = 1 := by
    intro Z j u v
    simp only [Q, ← Finset.sum_div]
    rw [div_eq_one_iff_eq (ne_of_gt hdenpos)]
    rw [Fintype.sum_prod_type]
    norm_cast
    have hinner : ∀ ω : Ω,
        ∑ τ : T, (Finset.univ.filter (fun U : Fin m → Bool =>
          U j = false ∧ prot ω (mkX_at Z j u U) (mkY_at Z j v U) = τ)).card = 2 ^ (m - 1) := by
      intro ω
      have hfib := (Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter (fun U : Fin m → Bool => U j = false))
        (t := Finset.univ)
        (f := fun U => prot ω (mkX_at Z j u U) (mkY_at Z j v U))
        (fun _ _ => Finset.mem_univ _)).symm
      have hcongr : ∑ τ : T, (Finset.univ.filter (fun U : Fin m → Bool =>
            U j = false ∧ prot ω (mkX_at Z j u U) (mkY_at Z j v U) = τ)).card =
          ∑ τ : T, ((Finset.univ.filter (fun U : Fin m → Bool => U j = false)).filter
            (fun U => prot ω (mkX_at Z j u U) (mkY_at Z j v U) = τ)).card := by
        apply Finset.sum_congr rfl; intro τ _; congr 1; ext U; simp [Finset.mem_filter]
      rw [hcongr, hfib, hUhalf j]
    simp_rw [hinner]
    simp [Finset.sum_const]
  have hQ00_err : ∀ Z j, ∑ ωτ ∈ Finset.univ.filter (fun ωτ : Ω × T => out ωτ.1 ωτ.2 = true),
      Q Z j false false ωτ ≤ 3 / 8 := by
    intro Z j
    have hle : ∑ ωτ ∈ Finset.univ.filter (fun ωτ : Ω × T => out ωτ.1 ωτ.2 = true),
        (Finset.univ.filter (fun U : Fin m → Bool =>
          U j = false ∧ prot ωτ.1 (mkX_at Z j false U) (mkY_at Z j false U) = ωτ.2)).card * 8 ≤
        3 * (Fintype.card Ω * 2 ^ (m - 1)) := by
      rw [← Finset.sum_mul]
      have hswap : ∑ ωτ ∈ Finset.univ.filter (fun ωτ : Ω × T => out ωτ.1 ωτ.2 = true),
          (Finset.univ.filter (fun U : Fin m → Bool =>
            U j = false ∧ prot ωτ.1 (mkX_at Z j false U) (mkY_at Z j false U) = ωτ.2)).card =
          ∑ U ∈ Finset.univ.filter (fun U : Fin m → Bool => U j = false),
            (Finset.univ.filter (fun ω : Ω =>
              out ω (prot ω (mkX_at Z j false U) (mkY_at Z j false U)) = true)).card := by
        trans (∑ ωτ ∈ Finset.univ.filter (fun ωτ : Ω × T => out ωτ.1 ωτ.2 = true),
          ∑ U ∈ Finset.univ.filter (fun U : Fin m → Bool => U j = false),
            if prot ωτ.1 (mkX_at Z j false U) (mkY_at Z j false U) = ωτ.2 then 1 else 0)
        · apply Finset.sum_congr rfl; intro ωτ _
          rw [Finset.sum_boole]
          congr 1; ext U; simp [Finset.mem_filter]
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro U _
          rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.card_eq_sum_ones, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro ω _
          have hswap_ite : ∑ τ : T, (if out ω τ = true then (if prot ω (mkX_at Z j false U) (mkY_at Z j false U) = τ then 1 else 0) else 0) =
              ∑ τ : T, (if prot ω (mkX_at Z j false U) (mkY_at Z j false U) = τ then (if out ω τ = true then 1 else 0) else 0) := by
            apply Finset.sum_congr rfl; intro τ _
            split_ifs <;> rfl
          rw [hswap_ite, Finset.sum_ite_eq]
          simp
      rw [hswap, mul_comm _ 8, Finset.mul_sum]
      calc ∑ U ∈ Finset.univ.filter (fun U : Fin m → Bool => U j = false),
            8 * (Finset.univ.filter (fun ω : Ω =>
              out ω (prot ω (mkX_at Z j false U) (mkY_at Z j false U)) = true)).card
          ≤ ∑ _U ∈ Finset.univ.filter (fun U : Fin m → Bool => U j = false),
            (3 * Fintype.card Ω) := by
            apply Finset.sum_le_sum; intro U _
            exact herr0 _ _ (disjoint_mkX_mkY_at Z j false false (Or.inl rfl) U)
        _ = 3 * (Fintype.card Ω * 2 ^ (m - 1)) := by
            rw [Finset.sum_const, hUhalf j, smul_eq_mul]; ring
    simp only [Q, ← Finset.sum_div]
    rw [div_le_iff₀ hdenpos]
    have hle' : ((∑ ωτ ∈ Finset.univ.filter (fun ωτ : Ω × T => out ωτ.1 ωτ.2 = true),
        (Finset.univ.filter (fun U : Fin m → Bool =>
          U j = false ∧ prot ωτ.1 (mkX_at Z j false U) (mkY_at Z j false U) = ωτ.2)).card : ℕ) : ℝ) * 8 ≤
        3 * ((Fintype.card Ω : ℝ) * (2 ^ (m - 1) : ℝ)) := by
      exact_mod_cast (by simpa [Finset.sum_mul] using hle)
    push_cast at hle' ⊢
    linarith
  have hQ11_err : ∀ Z j, ∑ ωτ ∈ Finset.univ.filter (fun ωτ : Ω × T => out ωτ.1 ωτ.2 = false),
      Q Z j true true ωτ ≤ 3 / 8 := by
    intro Z j
    have hle : ∑ ωτ ∈ Finset.univ.filter (fun ωτ : Ω × T => out ωτ.1 ωτ.2 = false),
        (Finset.univ.filter (fun U : Fin m → Bool =>
          U j = false ∧ prot ωτ.1 (mkX_at Z j true U) (mkY_at Z j true U) = ωτ.2)).card * 8 ≤
        3 * (Fintype.card Ω * 2 ^ (m - 1)) := by
      rw [← Finset.sum_mul]
      have hswap : ∑ ωτ ∈ Finset.univ.filter (fun ωτ : Ω × T => out ωτ.1 ωτ.2 = false),
          (Finset.univ.filter (fun U : Fin m → Bool =>
            U j = false ∧ prot ωτ.1 (mkX_at Z j true U) (mkY_at Z j true U) = ωτ.2)).card =
          ∑ U ∈ Finset.univ.filter (fun U : Fin m → Bool => U j = false),
            (Finset.univ.filter (fun ω : Ω =>
              out ω (prot ω (mkX_at Z j true U) (mkY_at Z j true U)) = false)).card := by
        trans (∑ ωτ ∈ Finset.univ.filter (fun ωτ : Ω × T => out ωτ.1 ωτ.2 = false),
          ∑ U ∈ Finset.univ.filter (fun U : Fin m → Bool => U j = false),
            if prot ωτ.1 (mkX_at Z j true U) (mkY_at Z j true U) = ωτ.2 then 1 else 0)
        · apply Finset.sum_congr rfl; intro ωτ _
          rw [Finset.sum_boole]
          congr 1; ext U; simp [Finset.mem_filter]
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro U _
          rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.card_eq_sum_ones, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro ω _
          have hswap_ite : ∑ τ : T, (if out ω τ = false then (if prot ω (mkX_at Z j true U) (mkY_at Z j true U) = τ then 1 else 0) else 0) =
              ∑ τ : T, (if prot ω (mkX_at Z j true U) (mkY_at Z j true U) = τ then (if out ω τ = false then 1 else 0) else 0) := by
            apply Finset.sum_congr rfl; intro τ _
            split_ifs <;> rfl
          rw [hswap_ite, Finset.sum_ite_eq]
          simp
      rw [hswap, mul_comm _ 8, Finset.mul_sum]
      calc ∑ U ∈ Finset.univ.filter (fun U : Fin m → Bool => U j = false),
            8 * (Finset.univ.filter (fun ω : Ω =>
              out ω (prot ω (mkX_at Z j true U) (mkY_at Z j true U)) = false)).card
          ≤ ∑ _U ∈ Finset.univ.filter (fun U : Fin m → Bool => U j = false),
            (3 * Fintype.card Ω) := by
            apply Finset.sum_le_sum; intro U _
            exact herr1 _ _ (not_disjoint_mkX_mkY_at_tt Z j U)
        _ = 3 * (Fintype.card Ω * 2 ^ (m - 1)) := by
            rw [Finset.sum_const, hUhalf j, smul_eq_mul]; ring
    simp only [Q, ← Finset.sum_div]
    rw [div_le_iff₀ hdenpos]
    have hle' : ((∑ ωτ ∈ Finset.univ.filter (fun ωτ : Ω × T => out ωτ.1 ωτ.2 = false),
        (Finset.univ.filter (fun U : Fin m → Bool =>
          U j = false ∧ prot ωτ.1 (mkX_at Z j true U) (mkY_at Z j true U) = ωτ.2)).card : ℕ) : ℝ) * 8 ≤
        3 * ((Fintype.card Ω : ℝ) * (2 ^ (m - 1) : ℝ)) := by
      exact_mod_cast (by simpa [Finset.sum_mul] using hle)
    push_cast at hle' ⊢
    linarith
  have hpair_jsd : ∀ (Z : Fin m → Bool) (j : Fin m),
      (1 / 128 : ℝ) ≤
        (1 / 2 : ℝ) * ∑ ωτ : Ω × T,
          (Q Z j false false ωτ * Real.log (2 * Q Z j false false ωτ / (Q Z j false false ωτ + Q Z j false true ωτ)) +
           Q Z j false true ωτ * Real.log (2 * Q Z j false true ωτ / (Q Z j false false ωτ + Q Z j false true ωτ))) +
        (1 / 2 : ℝ) * ∑ ωτ : Ω × T,
          (Q Z j false false ωτ * Real.log (2 * Q Z j false false ωτ / (Q Z j false false ωτ + Q Z j true false ωτ)) +
           Q Z j true false ωτ * Real.log (2 * Q Z j true false ωτ / (Q Z j false false ωτ + Q Z j true false ωτ))) := by
    intro Z j
    have hhel01 : (1 / 32 : ℝ) ≤
        (1 / 2 : ℝ) * ∑ ωτ : Ω × T, (Real.sqrt (Q Z j false false ωτ) - Real.sqrt (Q Z j true true ωτ)) ^ 2 :=
      hel_ge_of_err (Q Z j false false) (Q Z j true true) (fun ωτ => out ωτ.1 ωτ.2)
        (hQ_nonneg Z j false false) (hQ_nonneg Z j true true)
        (hQ_sum Z j false false) (hQ_sum Z j true true)
        (hQ00_err Z j) (hQ11_err Z j)
    have hcp : (1 / 2 : ℝ) * ∑ ωτ : Ω × T, (Real.sqrt (Q Z j false false ωτ) - Real.sqrt (Q Z j true true ωτ)) ^ 2 =
        (1 / 2 : ℝ) * ∑ ωτ : Ω × T, (Real.sqrt (Q Z j false true ωτ) - Real.sqrt (Q Z j true false ωτ)) ^ 2 := by
      have hexp : ∀ p q : Ω × T → ℝ, (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ q x) → ∑ x, p x = 1 → ∑ x, q x = 1 →
          (1 / 2 : ℝ) * ∑ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 =
          1 - ∑ x, Real.sqrt (p x * q x) := by
        intro p q hp hq hp1 hq1
        have hsq : ∀ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 = p x + q x - 2 * Real.sqrt (p x * q x) := by
          intro x; rw [Real.sqrt_mul (hp x)]
          have hp' := Real.sq_sqrt (hp x); have hq' := Real.sq_sqrt (hq x); nlinarith
        simp_rw [hsq]; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp1, hq1]; ring
      rw [hexp _ _ (hQ_nonneg Z j false false) (hQ_nonneg Z j true true) (hQ_sum Z j false false) (hQ_sum Z j true true)]
      rw [hexp _ _ (hQ_nonneg Z j false true) (hQ_nonneg Z j true false) (hQ_sum Z j false true) (hQ_sum Z j true false)]
      congr 1; apply Finset.sum_congr rfl; intro ωτ _
      congr 1
      have hcp_nat := cut_and_paste_count (prot ωτ.1) (hrect ωτ.1) Z j ωτ.2
      have hcp_r : ((Finset.univ.filter (fun U : Fin m → Bool =>
            U j = false ∧ prot ωτ.1 (mkX_at Z j false U) (mkY_at Z j false U) = ωτ.2)).card : ℝ) *
          ((Finset.univ.filter (fun U : Fin m → Bool =>
            U j = false ∧ prot ωτ.1 (mkX_at Z j true U) (mkY_at Z j true U) = ωτ.2)).card : ℝ) =
          ((Finset.univ.filter (fun U : Fin m → Bool =>
            U j = false ∧ prot ωτ.1 (mkX_at Z j false U) (mkY_at Z j true U) = ωτ.2)).card : ℝ) *
          ((Finset.univ.filter (fun U : Fin m → Bool =>
            U j = false ∧ prot ωτ.1 (mkX_at Z j true U) (mkY_at Z j false U) = ωτ.2)).card : ℝ) := by
        exact_mod_cast hcp_nat
      simp only [Q]
      rw [div_mul_div_comm, div_mul_div_comm, hcp_r]
    have htri : (1 / 2 : ℝ) * ∑ ωτ : Ω × T, (Real.sqrt (Q Z j false true ωτ) - Real.sqrt (Q Z j true false ωτ)) ^ 2 ≤
        2 * ((1 / 2 : ℝ) * ∑ ωτ : Ω × T, (Real.sqrt (Q Z j false false ωτ) - Real.sqrt (Q Z j false true ωτ)) ^ 2) +
        2 * ((1 / 2 : ℝ) * ∑ ωτ : Ω × T, (Real.sqrt (Q Z j false false ωτ) - Real.sqrt (Q Z j true false ωτ)) ^ 2) := by
      have hpt : ∀ ωτ : Ω × T,
          (Real.sqrt (Q Z j false true ωτ) - Real.sqrt (Q Z j true false ωτ)) ^ 2 ≤
          2 * (Real.sqrt (Q Z j false false ωτ) - Real.sqrt (Q Z j false true ωτ)) ^ 2 +
          2 * (Real.sqrt (Q Z j false false ωτ) - Real.sqrt (Q Z j true false ωτ)) ^ 2 := by
        intro ωτ
        nlinarith [sq_nonneg (2 * Real.sqrt (Q Z j false false ωτ) - Real.sqrt (Q Z j false true ωτ) - Real.sqrt (Q Z j true false ωτ))]
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun ωτ _ => hpt ωτ)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      linarith
    have hjsd1 : (1 / 2 : ℝ) * ∑ ωτ : Ω × T, (Real.sqrt (Q Z j false false ωτ) - Real.sqrt (Q Z j false true ωτ)) ^ 2 ≤
        ∑ ωτ : Ω × T,
          (Q Z j false false ωτ * Real.log (2 * Q Z j false false ωτ / (Q Z j false false ωτ + Q Z j false true ωτ)) +
           Q Z j false true ωτ * Real.log (2 * Q Z j false true ωτ / (Q Z j false false ωτ + Q Z j false true ωτ))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun ωτ _ => hel_le_jsd_scalar (hQ_nonneg Z j false false ωτ) (hQ_nonneg Z j false true ωτ))
    have hjsd2 : (1 / 2 : ℝ) * ∑ ωτ : Ω × T, (Real.sqrt (Q Z j false false ωτ) - Real.sqrt (Q Z j true false ωτ)) ^ 2 ≤
        ∑ ωτ : Ω × T,
          (Q Z j false false ωτ * Real.log (2 * Q Z j false false ωτ / (Q Z j false false ωτ + Q Z j true false ωτ)) +
           Q Z j true false ωτ * Real.log (2 * Q Z j true false ωτ / (Q Z j false false ωτ + Q Z j true false ωτ))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun ωτ _ => hel_le_jsd_scalar (hQ_nonneg Z j false false ωτ) (hQ_nonneg Z j true false ωτ))
    linarith
  set I_coord : (Fin m → Bool) → Ω → Fin m → ℝ := fun Z ω j =>
    (1 / 2 : ℝ) * ∑ τ : T,
      (let p0 : ℝ := ((Finset.univ.filter (fun U : Fin m → Bool =>
          U j = false ∧ prot ω (mkX Z U) (mkY Z U) = τ)).card : ℝ) / (2 ^ (m - 1) : ℝ)
       let p1 : ℝ := ((Finset.univ.filter (fun U : Fin m → Bool =>
          U j = true ∧ prot ω (mkX Z U) (mkY Z U) = τ)).card : ℝ) / (2 ^ (m - 1) : ℝ)
       p0 * Real.log (2 * p0 / (p0 + p1)) + p1 * Real.log (2 * p1 / (p0 + p1)))
  have hQ_to_I_false : ∀ (Z : Fin m → Bool) (j : Fin m), Z j = false →
      (1 / 2 : ℝ) * ∑ ωτ : Ω × T,
        (Q Z j false false ωτ * Real.log (2 * Q Z j false false ωτ / (Q Z j false false ωτ + Q Z j false true ωτ)) +
         Q Z j false true ωτ * Real.log (2 * Q Z j false true ωτ / (Q Z j false false ωτ + Q Z j false true ωτ))) =
      (1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, I_coord Z ω j := by
    intro Z j hZj
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ω _
    simp only [I_coord]
    rw [← mul_assoc, mul_comm (1 / (Fintype.card Ω : ℝ)) (1 / 2 : ℝ), mul_assoc]
    congr 1
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro τ _
    have hc0 : (Finset.univ.filter (fun U : Fin m → Bool =>
          U j = false ∧ prot ω (mkX_at Z j false U) (mkY_at Z j false U) = τ)).card =
        (Finset.univ.filter (fun U : Fin m → Bool =>
          U j = false ∧ prot ω (mkX Z U) (mkY Z U) = τ)).card := by
      congr 1; ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right (fun hUj => ?_)
      have hX : mkX_at Z j false U = mkX Z U := by
        ext i; by_cases hij : i = j <;> simp [mkX_at, mkX, hij, hZj, hUj]
      have hY : mkY_at Z j false U = mkY Z U := by
        ext i; by_cases hij : i = j <;> simp [mkY_at, mkY, hij, hZj, hUj]
      rw [hX, hY]
    have hc1 : (Finset.univ.filter (fun U : Fin m → Bool =>
          U j = false ∧ prot ω (mkX_at Z j false U) (mkY_at Z j true U) = τ)).card =
        (Finset.univ.filter (fun U : Fin m → Bool =>
          U j = true ∧ prot ω (mkX Z U) (mkY Z U) = τ)).card := by
      apply Finset.card_bij (fun U _ => Function.update U j true)
      · intro U hU
        rcases Finset.mem_filter.mp hU with ⟨_, _, hprot⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, by simp, ?_⟩
        have hX : mkX Z (Function.update U j true) = mkX_at Z j false U := by
          ext i; by_cases hij : i = j <;> simp [mkX_at, mkX, Function.update, hij, hZj]
        have hY : mkY Z (Function.update U j true) = mkY_at Z j true U := by
          ext i; by_cases hij : i = j <;> simp [mkY_at, mkY, Function.update, hij, hZj]
        rw [hX, hY]; exact hprot
      · intro U₁ hU₁ U₂ hU₂ heq
        funext i; by_cases hij : i = j
        · subst hij; rw [(Finset.mem_filter.mp hU₁).2.1, (Finset.mem_filter.mp hU₂).2.1]
        · have := congr_fun heq i; simpa [Function.update, hij] using this
      · intro U hU
        rcases Finset.mem_filter.mp hU with ⟨_, hUj, hprot⟩
        refine ⟨Function.update U j false, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, by simp, ?_⟩
          have hX : mkX_at Z j false (Function.update U j false) = mkX Z U := by
            ext i; by_cases hij : i = j <;> simp [mkX_at, mkX, Function.update, hij, hZj, hUj]
          have hY : mkY_at Z j true (Function.update U j false) = mkY Z U := by
            ext i; by_cases hij : i = j <;> simp [mkY_at, mkY, Function.update, hij, hZj, hUj]
          rw [hX, hY]; exact hprot
        · funext i; by_cases hij : i = j
          · subst hij; simp [hUj]
          · simp [Function.update, hij]
    set p0 : ℝ := ((Finset.univ.filter (fun U : Fin m → Bool =>
        U j = false ∧ prot ω (mkX Z U) (mkY Z U) = τ)).card : ℝ) / (2 ^ (m - 1) : ℝ)
    set p1 : ℝ := ((Finset.univ.filter (fun U : Fin m → Bool =>
        U j = true ∧ prot ω (mkX Z U) (mkY Z U) = τ)).card : ℝ) / (2 ^ (m - 1) : ℝ)
    have hQ0 : Q Z j false false (ω, τ) = p0 / (Fintype.card Ω : ℝ) := by
      simp only [Q, hc0, p0]; rw [div_div, mul_comm]
    have hQ1 : Q Z j false true (ω, τ) = p1 / (Fintype.card Ω : ℝ) := by
      simp only [Q, hc1, p1]; rw [div_div, mul_comm]
    rw [hQ0, hQ1]
    have hr0 : 2 * (p0 / (Fintype.card Ω : ℝ)) / (p0 / (Fintype.card Ω : ℝ) + p1 / (Fintype.card Ω : ℝ)) =
        2 * p0 / (p0 + p1) := by
      rw [← add_div]; field_simp [hΩne]
    have hr1 : 2 * (p1 / (Fintype.card Ω : ℝ)) / (p0 / (Fintype.card Ω : ℝ) + p1 / (Fintype.card Ω : ℝ)) =
        2 * p1 / (p0 + p1) := by
      rw [← add_div]; field_simp [hΩne]
    rw [hr0, hr1]; ring
  have hQ_to_I_true : ∀ (Z : Fin m → Bool) (j : Fin m), Z j = true →
      (1 / 2 : ℝ) * ∑ ωτ : Ω × T,
        (Q Z j false false ωτ * Real.log (2 * Q Z j false false ωτ / (Q Z j false false ωτ + Q Z j true false ωτ)) +
         Q Z j true false ωτ * Real.log (2 * Q Z j true false ωτ / (Q Z j false false ωτ + Q Z j true false ωτ))) =
      (1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, I_coord Z ω j := by
    intro Z j hZj
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ω _
    simp only [I_coord]
    rw [← mul_assoc, mul_comm (1 / (Fintype.card Ω : ℝ)) (1 / 2 : ℝ), mul_assoc]
    congr 1
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro τ _
    have hc0 : (Finset.univ.filter (fun U : Fin m → Bool =>
          U j = false ∧ prot ω (mkX_at Z j false U) (mkY_at Z j false U) = τ)).card =
        (Finset.univ.filter (fun U : Fin m → Bool =>
          U j = false ∧ prot ω (mkX Z U) (mkY Z U) = τ)).card := by
      congr 1; ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right (fun hUj => ?_)
      have hX : mkX_at Z j false U = mkX Z U := by
        ext i; by_cases hij : i = j <;> simp [mkX_at, mkX, hij, hZj, hUj]
      have hY : mkY_at Z j false U = mkY Z U := by
        ext i; by_cases hij : i = j <;> simp [mkY_at, mkY, hij, hZj, hUj]
      rw [hX, hY]
    have hc1 : (Finset.univ.filter (fun U : Fin m → Bool =>
          U j = false ∧ prot ω (mkX_at Z j true U) (mkY_at Z j false U) = τ)).card =
        (Finset.univ.filter (fun U : Fin m → Bool =>
          U j = true ∧ prot ω (mkX Z U) (mkY Z U) = τ)).card := by
      apply Finset.card_bij (fun U _ => Function.update U j true)
      · intro U hU
        rcases Finset.mem_filter.mp hU with ⟨_, _, hprot⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, by simp, ?_⟩
        have hX : mkX Z (Function.update U j true) = mkX_at Z j true U := by
          ext i; by_cases hij : i = j <;> simp [mkX_at, mkX, Function.update, hij, hZj]
        have hY : mkY Z (Function.update U j true) = mkY_at Z j false U := by
          ext i; by_cases hij : i = j <;> simp [mkY_at, mkY, Function.update, hij, hZj]
        rw [hX, hY]; exact hprot
      · intro U₁ hU₁ U₂ hU₂ heq
        funext i; by_cases hij : i = j
        · subst hij; rw [(Finset.mem_filter.mp hU₁).2.1, (Finset.mem_filter.mp hU₂).2.1]
        · have := congr_fun heq i; simpa [Function.update, hij] using this
      · intro U hU
        rcases Finset.mem_filter.mp hU with ⟨_, hUj, hprot⟩
        refine ⟨Function.update U j false, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, by simp, ?_⟩
          have hX : mkX_at Z j true (Function.update U j false) = mkX Z U := by
            ext i; by_cases hij : i = j <;> simp [mkX_at, mkX, Function.update, hij, hZj, hUj]
          have hY : mkY_at Z j false (Function.update U j false) = mkY Z U := by
            ext i; by_cases hij : i = j <;> simp [mkY_at, mkY, Function.update, hij, hZj, hUj]
          rw [hX, hY]; exact hprot
        · funext i; by_cases hij : i = j
          · subst hij; simp [hUj]
          · simp [Function.update, hij]
    set p0 : ℝ := ((Finset.univ.filter (fun U : Fin m → Bool =>
        U j = false ∧ prot ω (mkX Z U) (mkY Z U) = τ)).card : ℝ) / (2 ^ (m - 1) : ℝ)
    set p1 : ℝ := ((Finset.univ.filter (fun U : Fin m → Bool =>
        U j = true ∧ prot ω (mkX Z U) (mkY Z U) = τ)).card : ℝ) / (2 ^ (m - 1) : ℝ)
    have hQ0 : Q Z j false false (ω, τ) = p0 / (Fintype.card Ω : ℝ) := by
      simp only [Q, hc0, p0]; rw [div_div, mul_comm]
    have hQ1 : Q Z j true false (ω, τ) = p1 / (Fintype.card Ω : ℝ) := by
      simp only [Q, hc1, p1]; rw [div_div, mul_comm]
    rw [hQ0, hQ1]
    have hr0 : 2 * (p0 / (Fintype.card Ω : ℝ)) / (p0 / (Fintype.card Ω : ℝ) + p1 / (Fintype.card Ω : ℝ)) =
        2 * p0 / (p0 + p1) := by
      rw [← add_div]; field_simp [hΩne]
    have hr1 : 2 * (p1 / (Fintype.card Ω : ℝ)) / (p0 / (Fintype.card Ω : ℝ) + p1 / (Fintype.card Ω : ℝ)) =
        2 * p1 / (p0 + p1) := by
      rw [← add_div]; field_simp [hΩne]
    rw [hr0, hr1]; ring
  have hQ_upd : ∀ (Z : Fin m → Bool) (j : Fin m) (b u v : Bool) (ωτ : Ω × T),
      Q (Function.update Z j b) j u v ωτ = Q Z j u v ωτ := by
    intro Z j b u v ωτ
    simp only [Q]
    congr 3; ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right (fun _ => ?_)
    have hX : mkX_at (Function.update Z j b) j u U = mkX_at Z j u U := by
      ext i; by_cases hij : i = j <;> simp [mkX_at, Function.update, hij]
    have hY : mkY_at (Function.update Z j b) j v U = mkY_at Z j v U := by
      ext i; by_cases hij : i = j <;> simp [mkY_at, Function.update, hij]
    rw [hX, hY]
  have hsumZ_lower : ∀ j : Fin m,
      (2 ^ (m - 1) : ℝ) * (1 / 128 : ℝ) ≤
        ∑ Z : Fin m → Bool, (1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, I_coord Z ω j := by
    intro j
    have hpart : (Finset.univ : Finset (Fin m → Bool)) =
        Finset.univ.filter (fun Z => Z j = false) ∪ Finset.univ.filter (fun Z => Z j = true) := by
      ext Z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases Z j <;> simp
    have hdisj : Disjoint (Finset.univ.filter (fun Z : Fin m → Bool => Z j = false))
        (Finset.univ.filter (fun Z : Fin m → Bool => Z j = true)) := by
      rw [Finset.disjoint_filter]; intro Z _ h0 h1; rw [h0] at h1; cases h1
    conv_rhs => rw [hpart]
    rw [Finset.sum_union hdisj]
    have hbij_true : ∑ Z ∈ Finset.univ.filter (fun Z : Fin m → Bool => Z j = true),
        (1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, I_coord Z ω j =
        ∑ Z ∈ Finset.univ.filter (fun Z : Fin m → Bool => Z j = false),
          (1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, I_coord (Function.update Z j true) ω j := by
      apply Finset.sum_bij (fun Z _ => Function.update Z j false)
      · intro Z _; simp [Finset.mem_filter]
      · intro Z₁ hZ₁ Z₂ hZ₂ heq
        funext i; by_cases hij : i = j
        · subst hij; rw [(Finset.mem_filter.mp hZ₁).2, (Finset.mem_filter.mp hZ₂).2]
        · have := congr_fun heq i; simpa [Function.update, hij] using this
      · intro Z hZ
        refine ⟨Function.update Z j true, by simp [Finset.mem_filter], ?_⟩
        funext i; by_cases hij : i = j
        · subst hij; simp [(Finset.mem_filter.mp hZ).2]
        · simp [Function.update, hij]
      · intro Z hZ
        have heq : Function.update (Function.update Z j false) j true = Z := by
          funext i; by_cases hij : i = j
          · subst hij; simp [(Finset.mem_filter.mp hZ).2]
          · simp [Function.update, hij]
        rw [heq]
    rw [hbij_true, ← Finset.sum_add_distrib]
    calc (2 ^ (m - 1) : ℝ) * (1 / 128 : ℝ)
        = ∑ _Z ∈ Finset.univ.filter (fun Z : Fin m → Bool => Z j = false), (1 / 128 : ℝ) := by
          rw [Finset.sum_const, hUhalf j, nsmul_eq_mul]; push_cast; rfl
      _ ≤ ∑ Z ∈ Finset.univ.filter (fun Z : Fin m → Bool => Z j = false),
          ((1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, I_coord Z ω j +
           (1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, I_coord (Function.update Z j true) ω j) := by
          apply Finset.sum_le_sum; intro Z hZ
          have hZj : Z j = false := (Finset.mem_filter.mp hZ).2
          rw [← hQ_to_I_false Z j hZj, ← hQ_to_I_true (Function.update Z j true) j (by simp)]
          simp_rw [hQ_upd Z j true]
          exact hpair_jsd Z j
  have hsumj_upper : ∀ Z : Fin m → Bool,
      ∑ j : Fin m, (1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, I_coord Z ω j ≤
        Real.log (Fintype.card T : ℝ) := by
    intro Z
    rw [← Finset.mul_sum, Finset.sum_comm]
    calc (1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, ∑ j : Fin m, I_coord Z ω j
        ≤ (1 / (Fintype.card Ω : ℝ)) * ∑ _ω : Ω, Real.log (Fintype.card T : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro ω _
          exact sum_coord_info_le_log_card (fun U => prot ω (mkX Z U) (mkY Z U))
      _ = Real.log (Fintype.card T : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            one_div_mul_cancel hΩne, one_mul]
  have hcombined : (m : ℝ) * ((2 ^ (m - 1) : ℝ) * (1 / 128 : ℝ)) ≤
      (2 ^ m : ℝ) * Real.log (Fintype.card T : ℝ) := by
    calc (m : ℝ) * ((2 ^ (m - 1) : ℝ) * (1 / 128 : ℝ))
        = ∑ _j : Fin m, (2 ^ (m - 1) : ℝ) * (1 / 128 : ℝ) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin m, ∑ Z : Fin m → Bool, (1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, I_coord Z ω j :=
          Finset.sum_le_sum (fun j _ => hsumZ_lower j)
      _ = ∑ Z : Fin m → Bool, ∑ j : Fin m, (1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, I_coord Z ω j :=
          Finset.sum_comm
      _ ≤ ∑ _Z : Fin m → Bool, Real.log (Fintype.card T : ℝ) :=
          Finset.sum_le_sum (fun Z _ => hsumj_upper Z)
      _ = (2 ^ m : ℝ) * Real.log (Fintype.card T : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcardF : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
          rw [hcardF]; push_cast; rfl
  have h2eq : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hm1]
  have hlogT : Real.log (Fintype.card T : ℝ) ≤ (K : ℝ) := by
    have hTpos : (0 : ℝ) < Fintype.card T := Nat.cast_pos.mpr Fintype.card_pos
    have h1 : Real.log (Fintype.card T : ℝ) ≤ Real.log ((2 : ℝ) ^ K) := by
      apply Real.log_le_log hTpos
      exact_mod_cast hcard
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    rw [Real.log_pow] at h1
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    nlinarith
  have hm_real : (m : ℝ) ≤ 256 * (K : ℝ) := by
    rw [h2eq] at hcombined
    have hstep : (m : ℝ) ≤ 256 * Real.log (Fintype.card T : ℝ) := by nlinarith
    linarith
  exact_mod_cast hm_real

def boardMat {n p : ℕ} (H : Finset (Fin n × Fin n)) (r : Fin n × Fin n → ZMod p) :
    Matrix (Fin n) (Fin n) (ZMod p) :=
  fun i j => if (i, j) ∈ H then r (i, j) else 0

lemma det_eq_zero_of_no_perm {n p : ℕ} (H : Finset (Fin n × Fin n))
    (r : Fin n × Fin n → ZMod p)
    (hno : ¬ ∃ a : Equiv.Perm (Fin n), ∀ i, (i, a i) ∈ H) :
    (boardMat H r).det = 0 := by
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  have hex : ∃ i : Fin n, (σ i, i) ∉ H := by
    by_contra hall
    push Not at hall
    apply hno
    refine ⟨σ.symm, fun j => ?_⟩
    simpa using hall (σ.symm j)
  rcases hex with ⟨i, hi⟩
  have hprod : ∏ k : Fin n, boardMat H r (σ k) k = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [boardMat, hi])
  simp [hprod]

lemma det_zero_card_le {p : ℕ} [Fact p.Prime] :
    ∀ (n : ℕ) (H : Finset (Fin n × Fin n)),
      (∃ a : Equiv.Perm (Fin n), ∀ i, (i, a i) ∈ H) →
      p * (Finset.univ.filter (fun r : Fin n × Fin n → ZMod p => (boardMat H r).det = 0)).card
        ≤ n * p ^ (n * n)
  | 0, H, _ => by
      have hdet : ∀ r : Fin 0 × Fin 0 → ZMod p, (boardMat H r).det ≠ 0 := by
        intro r
        rw [Matrix.det_isEmpty]
        exact one_ne_zero
      have hcard : (Finset.univ.filter (fun r : Fin 0 × Fin 0 → ZMod p => (boardMat H r).det = 0)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r _
        exact hdet r
      simp
  | n + 1, H, ⟨a, ha⟩ => by
      have hp_pos : 0 < p := (Fact.out : p.Prime).pos
      let j₀ : Fin (n + 1) := a 0
      have hj₀_mem : (0, j₀) ∈ H := ha 0
      have ha_succ_ne : ∀ i : Fin n, a i.succ ≠ j₀ := by
        intro i h
        have := a.injective h
        exact Fin.succ_ne_zero i this
      let f' : Fin n → Fin n := fun i => (Fin.exists_succAbove_eq (ha_succ_ne i)).choose
      have hf'_spec : ∀ i : Fin n, j₀.succAbove (f' i) = a i.succ := fun i =>
        (Fin.exists_succAbove_eq (ha_succ_ne i)).choose_spec
      have hf'_inj : Function.Injective f' := by
        intro i₁ i₂ heq
        have h1 : a i₁.succ = a i₂.succ := by rw [← hf'_spec i₁, ← hf'_spec i₂, heq]
        exact Fin.succ_injective n (a.injective h1)
      let a' : Equiv.Perm (Fin n) := Equiv.ofBijective f' ((Finite.injective_iff_bijective).mp hf'_inj)
      let H' : Finset (Fin n × Fin n) :=
        Finset.univ.filter (fun x : Fin n × Fin n => (x.1.succ, j₀.succAbove x.2) ∈ H)
      have ha' : ∀ i : Fin n, (i, a' i) ∈ H' := by
        intro i
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        change (i.succ, j₀.succAbove (f' i)) ∈ H
        rw [hf'_spec i]
        exact ha i.succ
      have hIH := det_zero_card_le (p := p) n H' ⟨a', ha'⟩
      let toTuple : (Fin (n + 1) × Fin (n + 1) → ZMod p) →
          ((Fin n × Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p)) × ZMod p :=
        fun r =>
          (((fun x => r (x.1.succ, j₀.succAbove x.2)),
            (fun i => r (i.succ, j₀)),
            (fun j => r (0, j₀.succAbove j))),
           r (0, j₀))
      have htoTuple_inj : Function.Injective toTuple := by
        intro r₁ r₂ heq
        rcases Prod.mk.inj heq with ⟨h3, hv⟩
        rcases Prod.mk.inj h3 with ⟨hsub, h2⟩
        rcases Prod.mk.inj h2 with ⟨hcol, hrow⟩
        funext ⟨i, j⟩
        refine Fin.cases ?_ ?_ i
        · by_cases hj : j = j₀
          · subst hj; exact hv
          · rcases Fin.exists_succAbove_eq hj with ⟨j', rfl⟩
            exact congr_fun hrow j'
        · intro i'
          by_cases hj : j = j₀
          · subst hj; exact congr_fun hcol i'
          · rcases Fin.exists_succAbove_eq hj with ⟨j', rfl⟩
            exact congr_fun hsub (i', j')
      have hdet_split : ∀ r : Fin (n + 1) × Fin (n + 1) → ZMod p,
          ∃ rest : ZMod p,
            (∀ r' : Fin (n + 1) × Fin (n + 1) → ZMod p,
              (toTuple r').1 = (toTuple r).1 →
              (boardMat H r').det =
                (-1 : ZMod p) ^ (j₀ : ℕ) * r' (0, j₀) * (boardMat H' (toTuple r).1.1).det + rest) := by
        intro r
        let rest : ZMod p :=
          ∑ j ∈ Finset.univ.erase j₀,
            (-1 : ZMod p) ^ (j : ℕ) * boardMat H r 0 j *
              ((boardMat H r).submatrix Fin.succ j.succAbove).det
        refine ⟨rest, fun r' hsame => ?_⟩
        rcases Prod.mk.inj hsame with ⟨hsub, h2⟩
        rcases Prod.mk.inj h2 with ⟨hcol, hrow⟩
        rw [Matrix.det_succ_row_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        have hmain_sub : (boardMat H r').submatrix Fin.succ j₀.succAbove = boardMat H' (toTuple r).1.1 := by
          ext i j
          simp only [Matrix.submatrix_apply, boardMat, H', Finset.mem_filter, Finset.mem_univ, true_and]
          have hval : r' (i.succ, j₀.succAbove j) = (toTuple r).1.1 (i, j) := congr_fun hsub (i, j)
          rw [hval]
        have h0j₀ : boardMat H r' 0 j₀ = r' (0, j₀) := by simp [boardMat, hj₀_mem]
        rw [h0j₀, hmain_sub]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        rcases Fin.exists_succAbove_eq hne with ⟨j', rfl⟩
        have h0j : boardMat H r' 0 (j₀.succAbove j') = boardMat H r 0 (j₀.succAbove j') := by
          simp only [boardMat]
          have := congr_fun hrow j'
          rw [this]
        have hsub_eq : (boardMat H r').submatrix Fin.succ (j₀.succAbove j').succAbove =
            (boardMat H r).submatrix Fin.succ (j₀.succAbove j').succAbove := by
          ext i k
          simp only [Matrix.submatrix_apply, boardMat]
          by_cases hk : (j₀.succAbove j').succAbove k = j₀
          · rw [hk]; have := congr_fun hcol i; rw [this]
          · rcases Fin.exists_succAbove_eq hk with ⟨k', hk'⟩
            rw [← hk']
            have := congr_fun hsub (i, k')
            rw [this]
        rw [h0j, hsub_eq]
      set Zset := Finset.univ.filter (fun r : Fin (n + 1) × Fin (n + 1) → ZMod p => (boardMat H r).det = 0)
      set Z1 := Zset.filter (fun r => (boardMat H' (toTuple r).1.1).det = 0)
      set Z2 := Zset.filter (fun r => (boardMat H' (toTuple r).1.1).det ≠ 0)
      have hZ_card : Zset.card = Z1.card + Z2.card := by
        have hu : Z1 ∪ Z2 = Zset := by
          ext r; simp only [Z1, Z2, Finset.mem_union, Finset.mem_filter]
          by_cases h : (boardMat H' (toTuple r).1.1).det = 0 <;> simp [h]
        have hd : Disjoint Z1 Z2 := by
          rw [Finset.disjoint_filter]; intro r _ h1 h2; exact h2 h1
        rw [← Finset.card_union_of_disjoint hd, hu]
      set BadSub := Finset.univ.filter (fun rs : Fin n × Fin n → ZMod p => (boardMat H' rs).det = 0)
      have hZ1_le : Z1.card ≤ BadSub.card * p ^ (2 * n + 1) := by
        let target : Finset (((Fin n × Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p)) × ZMod p) :=
          (BadSub ×ˢ ((Finset.univ : Finset (Fin n → ZMod p)) ×ˢ
            (Finset.univ : Finset (Fin n → ZMod p)))) ×ˢ (Finset.univ : Finset (ZMod p))
        have himg : Z1.card ≤ target.card := by
          apply Finset.card_le_card_of_injOn toTuple
          · intro r hr
            rcases Finset.mem_filter.mp hr with ⟨_, hdet0⟩
            simp only [target, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true,
              BadSub, Finset.mem_filter, true_and]
            exact hdet0
          · intro r₁ _ r₂ _ heq; exact htoTuple_inj heq
        have hcardP : target.card = BadSub.card * p ^ (2 * n + 1) := by
          simp only [target, Finset.card_product, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, ZMod.card]
          ring
        omega
      have hZ2_le : Z2.card ≤ p ^ (n * n + 2 * n) := by
        have hinj : Set.InjOn (fun r => (toTuple r).1) Z2 := by
          intro r₁ hr₁ r₂ hr₂ hsame
          rcases Finset.mem_filter.mp hr₁ with ⟨hZ₁, hminor_ne⟩
          rcases Finset.mem_filter.mp hr₂ with ⟨hZ₂, _⟩
          have hd₁ : (boardMat H r₁).det = 0 := (Finset.mem_filter.mp hZ₁).2
          have hd₂ : (boardMat H r₂).det = 0 := (Finset.mem_filter.mp hZ₂).2
          rcases hdet_split r₁ with ⟨rest, hrest⟩
          have e1 := hrest r₁ rfl
          have e2 := hrest r₂ hsame.symm
          rw [hd₁] at e1
          rw [hd₂] at e2
          have hcoeff : (-1 : ZMod p) ^ (j₀ : ℕ) * (boardMat H' (toTuple r₁).1.1).det ≠ 0 := by
            apply mul_ne_zero
            · exact pow_ne_zero _ (by simp)
            · exact hminor_ne
          have hv_eq : r₁ (0, j₀) = r₂ (0, j₀) := by
            have heq12 : (-1 : ZMod p) ^ (j₀ : ℕ) * r₁ (0, j₀) * (boardMat H' (toTuple r₁).1.1).det + rest =
                (-1 : ZMod p) ^ (j₀ : ℕ) * r₂ (0, j₀) * (boardMat H' (toTuple r₁).1.1).det + rest :=
              e1.symm.trans e2
            have heq12' : (-1 : ZMod p) ^ (j₀ : ℕ) * r₁ (0, j₀) * (boardMat H' (toTuple r₁).1.1).det =
                (-1 : ZMod p) ^ (j₀ : ℕ) * r₂ (0, j₀) * (boardMat H' (toTuple r₁).1.1).det :=
              by exact add_right_cancel heq12
            have hdiff : ((-1 : ZMod p) ^ (j₀ : ℕ) * (boardMat H' (toTuple r₁).1.1).det) *
                (r₁ (0, j₀) - r₂ (0, j₀)) = 0 := by
              calc ((-1 : ZMod p) ^ (j₀ : ℕ) * (boardMat H' (toTuple r₁).1.1).det) *
                    (r₁ (0, j₀) - r₂ (0, j₀))
                  = (-1 : ZMod p) ^ (j₀ : ℕ) * r₁ (0, j₀) * (boardMat H' (toTuple r₁).1.1).det -
                    (-1 : ZMod p) ^ (j₀ : ℕ) * r₂ (0, j₀) * (boardMat H' (toTuple r₁).1.1).det := by ring
                _ = 0 := sub_eq_zero.mpr heq12'
            rcases mul_eq_zero.mp hdiff with hc | hsub0
            · exact (hcoeff hc).elim
            · exact sub_eq_zero.mp hsub0
          apply htoTuple_inj
          exact Prod.ext hsame hv_eq
        have himg : Z2.card ≤ (Finset.univ : Finset ((Fin n × Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p))).card :=
          Finset.card_le_card_of_injOn (fun r => (toTuple r).1) (fun _ _ => Finset.mem_univ _) hinj
        have hcardU : (Finset.univ : Finset ((Fin n × Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p))).card =
            p ^ (n * n + 2 * n) := by
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
          rw [← pow_add, ← pow_add]
          congr 1; ring
        omega
      have h1 : p * Z1.card ≤ n * p ^ ((n + 1) * (n + 1)) := by
        calc p * Z1.card
            ≤ p * (BadSub.card * p ^ (2 * n + 1)) := Nat.mul_le_mul_left p hZ1_le
          _ = (p * BadSub.card) * p ^ (2 * n + 1) := by ring
          _ ≤ (n * p ^ (n * n)) * p ^ (2 * n + 1) := Nat.mul_le_mul_right _ hIH
          _ = n * (p ^ (n * n) * p ^ (2 * n + 1)) := by ring
          _ = n * p ^ ((n + 1) * (n + 1)) := by
              rw [← pow_add]; congr 2; ring
      have h2 : p * Z2.card ≤ p ^ ((n + 1) * (n + 1)) := by
        calc p * Z2.card
            ≤ p * p ^ (n * n + 2 * n) := Nat.mul_le_mul_left p hZ2_le
          _ = p ^ ((n + 1) * (n + 1)) := by
              rw [← pow_succ']; congr 1; ring
      calc p * Zset.card
          = p * Z1.card + p * Z2.card := by rw [hZ_card, mul_add]
        _ ≤ n * p ^ ((n + 1) * (n + 1)) + p ^ ((n + 1) * (n + 1)) := Nat.add_le_add h1 h2
        _ = (n + 1) * p ^ ((n + 1) * (n + 1)) := by ring

abbrev TableMsg {n : ℕ} (S : Finset (Fin n)) (k : ℕ) : Type :=
  ↥(S.powersetCard k) → Bool

lemma card_tableMsg {n : ℕ} (S : Finset (Fin n)) (k : ℕ) :
    Fintype.card (TableMsg S k) = 2 ^ (S.card.choose k) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_powersetCard]

lemma alice_bob_table_equiv {n : ℕ} (A C J : Finset (Fin n)) (hCJ : Disjoint C J)
    (_hCA : C.card ≤ A.card) (_hACS : A.card ≤ C.card + (Finset.univ \ (C ∪ J)).card) :
    let S := Finset.univ \ (C ∪ J)
    let k := A.card - C.card
    ∃ (alice : Finset (Fin n × Fin n) → TableMsg S k)
      (bob : Finset (Fin n × Fin n) → TableMsg S k → Bool),
      ∀ (HA HB : Finset (Fin n × Fin n)),
        HA ⊆ A.product (C ∪ S) →
        HB ⊆ (Finset.univ \ A).product (J ∪ S) →
        (bob HB (alice HA) = true ↔ ∃ a : Equiv.Perm (Fin n), ∀ i, (i, a i) ∈ HA ∪ HB) := by
  classical
  intro S k
  let alice : Finset (Fin n × Fin n) → TableMsg S k := fun HA T =>
    decide (∃ f : ↥A ≃ ↥(C ∪ T.1), ∀ i : ↥A, (i.1, (f i).1) ∈ HA)
  let bob : Finset (Fin n × Fin n) → TableMsg S k → Bool := fun HB msg =>
    decide (∃ T : ↥(S.powersetCard k), msg T = true ∧
      ∃ g : ↥(Finset.univ \ A) ≃ ↥(J ∪ (S \ T.1)), ∀ i : ↥(Finset.univ \ A), (i.1, (g i).1) ∈ HB)
  refine ⟨alice, bob, fun HA HB hHA hHB => ?_⟩
  simp only [bob, alice, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨T, hT⟩, ⟨f, hf⟩, ⟨g, hg⟩⟩
    have hTS : T ⊆ S := (Finset.mem_powersetCard.mp hT).1
    have hCT_disj : Disjoint (C ∪ T) (J ∪ (S \ T)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hS_def : ∀ y ∈ S, y ∉ C ∧ y ∉ J := by
        intro y hy; simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hy; exact hy
      rcases Finset.mem_union.mp hx1 with hxC | hxT <;> rcases Finset.mem_union.mp hx2 with hxJ | hxST
      · exact Finset.disjoint_left.mp hCJ hxC hxJ
      · exact (hS_def x (Finset.mem_sdiff.mp hxST).1).1 hxC
      · exact (hS_def x (hTS hxT)).2 hxJ
      · exact (Finset.mem_sdiff.mp hxST).2 hxT
    have hCT_union : (C ∪ T) ∪ (J ∪ (S \ T)) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true, S, true_and, not_or]
      by_cases hxC : x ∈ C
      · exact Or.inl (Or.inl hxC)
      · by_cases hxJ : x ∈ J
        · exact Or.inr (Or.inl hxJ)
        · by_cases hxT : x ∈ T
          · exact Or.inl (Or.inr hxT)
          · exact Or.inr (Or.inr ⟨⟨hxC, hxJ⟩, hxT⟩)
    let eDom : Fin n ≃ ↥A ⊕ ↥(Finset.univ \ A) :=
      { toFun := fun i => if h : i ∈ A then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, by simp [h]⟩
        invFun := fun s => s.elim Subtype.val Subtype.val
        left_inv := fun i => by by_cases h : i ∈ A <;> simp [h]
        right_inv := fun s => by
          rcases s with ⟨i, hi⟩ | ⟨i, hi⟩
          · simp [hi]
          · have hni : i ∉ A := (Finset.mem_sdiff.mp hi).2
            simp [hni] }
    let eCod : ↥(C ∪ T) ⊕ ↥(J ∪ (S \ T)) ≃ Fin n :=
      { toFun := fun s => s.elim Subtype.val Subtype.val
        invFun := fun j =>
          if h : j ∈ C ∪ T then Sum.inl ⟨j, h⟩
          else Sum.inr ⟨j, by
            have := Finset.ext_iff.mp hCT_union j
            have hj : j ∈ (C ∪ T) ∪ (J ∪ (S \ T)) := this.mpr (Finset.mem_univ j)
            exact (Finset.mem_union.mp hj).resolve_left h⟩
        left_inv := fun s => by
          rcases s with ⟨j, hj⟩ | ⟨j, hj⟩
          · simp [hj]
          · have hnj : j ∉ C ∪ T := fun h => Finset.disjoint_left.mp hCT_disj h hj
            simp [hnj]
        right_inv := fun j => by by_cases h : j ∈ C ∪ T <;> simp [h] }
    let a : Equiv.Perm (Fin n) := (eDom.trans (Equiv.sumCongr f g)).trans eCod
    refine ⟨a, fun i => ?_⟩
    by_cases hi : i ∈ A
    · have hai : a i = (f ⟨i, hi⟩).1 := by simp [a, eDom, eCod, hi]
      rw [hai]; exact Finset.mem_union_left _ (hf ⟨i, hi⟩)
    · have hi' : i ∈ Finset.univ \ A := by simp [hi]
      have hai : a i = (g ⟨i, hi'⟩).1 := by simp [a, eDom, eCod, hi]
      rw [hai]; exact Finset.mem_union_right _ (hg ⟨i, hi'⟩)
  · rintro ⟨a, ha⟩
    have haA : ∀ i ∈ A, (i, a i) ∈ HA := by
      intro i hi
      rcases Finset.mem_union.mp (ha i) with h | h
      · exact h
      · exfalso
        have := (Finset.mem_product.mp (hHB h)).1
        exact (Finset.mem_sdiff.mp this).2 hi
    have haB : ∀ i ∉ A, (i, a i) ∈ HB := by
      intro i hi
      rcases Finset.mem_union.mp (ha i) with h | h
      · exfalso; exact hi (Finset.mem_product.mp (hHA h)).1
      · exact h
    have hC_sub : C ⊆ A.image a := by
      intro c hc
      rw [Finset.mem_image]
      refine ⟨a.symm c, ?_, a.apply_symm_apply c⟩
      by_contra hnot
      have hmem := haB (a.symm c) hnot
      have hcJS : c ∈ J ∪ S := by
        have := (Finset.mem_product.mp (hHB hmem)).2
        simpa using this
      rcases Finset.mem_union.mp hcJS with hcJ | hcS
      · exact Finset.disjoint_left.mp hCJ hc hcJ
      · simp only [S, Finset.mem_sdiff, Finset.mem_union] at hcS
        exact hcS.2 (Or.inl hc)
    let T : Finset (Fin n) := A.image a \ C
    have hTS : T ⊆ S := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxim, hxC⟩
      rcases Finset.mem_image.mp hxim with ⟨i, hiA, rfl⟩
      have hmem := (Finset.mem_product.mp (hHA (haA i hiA))).2
      exact (Finset.mem_union.mp hmem).resolve_left hxC
    have hTcard : T.card = k := by
      have himcard : (A.image a).card = A.card := Finset.card_image_of_injective A a.injective
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC_sub, himcard]
    have hTmem : T ∈ S.powersetCard k := Finset.mem_powersetCard.mpr ⟨hTS, hTcard⟩
    have hCT_eq : C ∪ T = A.image a := Finset.union_sdiff_of_subset hC_sub
    refine ⟨⟨T, hTmem⟩, ?_, ?_⟩
    · refine ⟨{
        toFun := fun i => ⟨a i.1, by rw [hCT_eq]; exact Finset.mem_image_of_mem a i.2⟩
        invFun := fun j => ⟨a.symm j.1, by
          have hj : j.1 ∈ A.image a := by rw [← hCT_eq]; exact j.2
          rcases Finset.mem_image.mp hj with ⟨i, hi, hij⟩
          have : a.symm j.1 = i := by rw [← hij]; simp
          rw [this]; exact hi⟩
        left_inv := fun i => Subtype.ext (a.symm_apply_apply i.1)
        right_inv := fun j => Subtype.ext (a.apply_symm_apply j.1) }, fun i => haA i.1 i.2⟩
    · have hJS_eq : J ∪ (S \ T) = (Finset.univ \ A).image a := by
        ext y
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and, S, not_or]
        constructor
        · intro hy
          refine ⟨a.symm y, ?_, a.apply_symm_apply y⟩
          intro hA
          have hy_im : y ∈ A.image a := Finset.mem_image.mpr ⟨a.symm y, hA, a.apply_symm_apply y⟩
          rcases hy with hyJ | ⟨⟨hyC, _⟩, hyT⟩
          · have hmem := (Finset.mem_product.mp (hHA (haA (a.symm y) hA))).2
            have hyCS : y ∈ C ∪ S := by simpa using hmem
            rcases Finset.mem_union.mp hyCS with hyC | hyS
            · exact Finset.disjoint_left.mp hCJ hyC hyJ
            · simp only [S, Finset.mem_sdiff, Finset.mem_union] at hyS
              exact hyS.2 (Or.inr hyJ)
          · exact hyT (Finset.mem_sdiff.mpr ⟨hy_im, hyC⟩)
        · rintro ⟨i, hi, rfl⟩
          have hmem := (Finset.mem_product.mp (hHB (haB i hi))).2
          rcases Finset.mem_union.mp hmem with hJ | hS
          · exact Or.inl hJ
          · right
            refine ⟨by simpa [S] using hS, ?_⟩
            intro hT'
            have him : a i ∈ A.image a := (Finset.mem_sdiff.mp hT').1
            rcases Finset.mem_image.mp him with ⟨i', hi', heq⟩
            exact hi (a.injective heq ▸ hi')
      refine ⟨{
        toFun := fun i => ⟨a i.1, by rw [hJS_eq]; exact Finset.mem_image_of_mem a i.2⟩
        invFun := fun j => ⟨a.symm j.1, by
          have hj : j.1 ∈ (Finset.univ \ A).image a := by rw [← hJS_eq]; exact j.2
          rcases Finset.mem_image.mp hj with ⟨i, hi, hij⟩
          have : a.symm j.1 = i := by rw [← hij]; simp
          rw [this]; exact hi⟩
        left_inv := fun i => Subtype.ext (a.symm_apply_apply i.1)
        right_inv := fun j => Subtype.ext (a.apply_symm_apply j.1) }, fun i => haB i.1 (Finset.mem_sdiff.mp i.2).2⟩

abbrev FieldMsg {n : ℕ} (p : ℕ) (S : Finset (Fin n)) (k : ℕ) : Type :=
  Option (↥(S.powersetCard k) × (Fin k → Fin (S.card - k) → ZMod p))

lemma card_fieldMsg {n p : ℕ} [NeZero p] (S : Finset (Fin n)) (k : ℕ) :
    Fintype.card (FieldMsg p S k) = 1 + S.card.choose k * p ^ (k * (S.card - k)) := by
  simp only [FieldMsg, Fintype.card_option, Fintype.card_prod, Fintype.card_coe,
    Finset.card_powersetCard, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [← pow_mul, mul_comm (S.card - k) k, add_comm]

lemma det_submatrix_ne_zero_iff {α β R : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [CommRing R] [Nontrivial R] (M : Matrix α α R) (e₁ e₂ : β ≃ α) :
    (M.submatrix e₁ e₂).det ≠ 0 ↔ M.det ≠ 0 := by
  let σ : Equiv.Perm α := e₁.symm.trans e₂
  have hsub : M.submatrix e₁ e₂ = (M.submatrix id σ).submatrix e₁ e₁ := by
    ext i j; simp [σ]
  rw [hsub, Matrix.det_submatrix_equiv_self]
  have htr : (M.submatrix id σ).det = (M.transpose.submatrix σ id).det := by
    rw [← Matrix.det_transpose]; rfl
  rw [htr, Matrix.det_permute, Matrix.det_transpose]
  have hunit : IsUnit ((Equiv.Perm.sign σ : ℤ) : R) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
    · simp
    · simp
  constructor
  · intro h h0; exact h (by simp [h0])
  · intro h h0; exact h (hunit.mul_right_eq_zero.mp h0)

lemma exists_pivot_subset_of_det_ne_zero {n p : ℕ} [Fact p.Prime]
    (A C J : Finset (Fin n)) (_hCJ : Disjoint C J)
    (hCA : C.card ≤ A.card)
    (M : Matrix (Fin n) (Fin n) (ZMod p))
    (hAJ : ∀ i ∈ A, ∀ j ∈ J, M i j = 0)
    (hAcC : ∀ i ∉ A, ∀ j ∈ C, M i j = 0)
    (hdet : M.det ≠ 0) :
    let S := Finset.univ \ (C ∪ J)
    let k := A.card - C.card
    ∃ T₀ : ↥(S.powersetCard k),
      LinearIndependent (ZMod p) (fun j : ↥(C ∪ T₀.1) => fun i : ↥A => M i.1 j.1) := by
  classical
  intro S k
  let colA : Fin n → (↥A → ZMod p) := fun j i => M i.1 j
  let Valid : Finset (Finset (Fin n)) :=
    S.powerset.filter (fun T => LinearIndependent (ZMod p) (fun j : ↥(C ∪ T) => colA j.1))
  have hEmpty : ∅ ∈ Valid := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.empty_subset S, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let w : Fin n → ZMod p := fun j => if h : j ∈ C ∪ ∅ then g ⟨j, h⟩ else 0
    have hMw : M.mulVec w = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      by_cases hi : i ∈ A
      · have hgi := congr_fun hg ⟨i, hi⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, colA] at hgi
        have hsum : ∑ j : Fin n, M i j * w j = ∑ j : ↥(C ∪ ∅), g j * M i j.1 := by
          have h1 : ∑ j : Fin n, M i j * w j = ∑ j ∈ C ∪ ∅, M i j * w j := by
            symm; apply Finset.sum_subset (Finset.subset_univ _)
            intro j _ hj; simp only [w, hj, ↓reduceDIte, mul_zero]
          rw [h1, ← Finset.sum_attach (C ∪ ∅)]
          apply Finset.sum_congr rfl; intro j _
          simp only [w, j.2, ↓reduceDIte, mul_comm]
        rw [hsum]; exact hgi
      · apply Finset.sum_eq_zero; intro j _
        by_cases hj : j ∈ C ∪ ∅
        · have hjC : j ∈ C := by simpa using hj
          simp only [hAcC i hi j hjC, zero_mul]
        · simp only [w, hj, ↓reduceDIte, mul_zero]
    have hw0 : w = 0 := by
      by_contra hne
      exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hne, hMw⟩)
    intro j
    have hval := congr_fun hw0 j.1
    simp only [w, j.2, ↓reduceDIte, Pi.zero_apply] at hval
    exact hval
  have hValid_ne : Valid.Nonempty := ⟨∅, hEmpty⟩
  rcases Finset.exists_max_image Valid Finset.card hValid_ne with ⟨T₀, hT₀_mem, hT₀_max⟩
  rcases Finset.mem_filter.mp hT₀_mem with ⟨hT₀_pow, hT₀_li⟩
  have hT₀_sub : T₀ ⊆ S := Finset.mem_powerset.mp hT₀_pow
  have hspan_S : ∀ s ∈ S, colA s ∈ Submodule.span (ZMod p) (Set.range (fun j : ↥(C ∪ T₀) => colA j.1)) := by
    intro s hs
    by_cases hsT : s ∈ T₀
    · exact Submodule.subset_span ⟨⟨s, Finset.mem_union_right C hsT⟩, rfl⟩
    · by_contra hnotspan
      have hsCT : s ∉ C ∪ T₀ := by
        intro h
        rcases Finset.mem_union.mp h with hsC | hsT'
        · simp only [S, Finset.mem_sdiff, Finset.mem_union] at hs
          exact hs.2 (Or.inl hsC)
        · exact hsT hsT'
      have hli_ins : LinearIndependent (ZMod p) (fun j : ↥(C ∪ insert s T₀) => colA j.1) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        let s₀ : ↥(C ∪ insert s T₀) := ⟨s, Finset.mem_union_right C (Finset.mem_insert_self s T₀)⟩
        let emb : ↥(C ∪ T₀) → ↥(C ∪ insert s T₀) := fun j =>
          ⟨j.1, by
            rcases Finset.mem_union.mp j.2 with hC | hT
            · exact Finset.mem_union_left _ hC
            · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hT)⟩
        have hsplit : ∑ j : ↥(C ∪ insert s T₀), g j • colA j.1 =
            g s₀ • colA s + ∑ j : ↥(C ∪ T₀), g (emb j) • colA j.1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
          congr 1
          symm
          refine Finset.sum_nbij emb ?_ ?_ ?_ (fun _ _ => rfl)
          · intro j _
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ _⟩
            intro heq
            have hval : j.1 = s := congr_arg Subtype.val heq
            exact hsCT (hval ▸ j.2)
          · intro j₁ _ j₂ _ heq
            have hval := congr_arg Subtype.val heq
            exact Subtype.ext hval
          · intro y hy
            rw [Finset.mem_coe, Finset.mem_erase] at hy
            have hyne : y.1 ≠ s := fun h => hy.1 (Subtype.ext h)
            have hyCT : y.1 ∈ C ∪ T₀ := by
              rcases Finset.mem_union.mp y.2 with hC | hT
              · exact Finset.mem_union_left _ hC
              · exact Finset.mem_union_right _ ((Finset.mem_insert.mp hT).resolve_left hyne)
            exact ⟨⟨y.1, hyCT⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Subtype.ext rfl⟩
        have hgs0 : g s₀ = 0 := by
          by_contra hne
          apply hnotspan
          rw [hsplit] at hg
          have hcol_eq : colA s = ∑ j : ↥(C ∪ T₀), (-(g s₀)⁻¹ * g (emb j)) • colA j.1 := by
            have hmul : g s₀ • colA s = -(∑ j : ↥(C ∪ T₀), g (emb j) • colA j.1) :=
              eq_neg_of_add_eq_zero_left hg
            have hinv := congr_arg (fun v => (g s₀)⁻¹ • v) hmul
            simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg, Finset.smul_sum] at hinv
            rw [hinv, ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro j _
            simp
          rw [hcol_eq]
          apply Submodule.sum_mem
          intro j _
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        have hg_rest : ∑ j : ↥(C ∪ T₀), g (emb j) • colA j.1 = 0 := by
          rw [hsplit, hgs0, zero_smul, zero_add] at hg
          exact hg
        have hzero := (Fintype.linearIndependent_iff.mp hT₀_li) (fun j => g (emb j)) hg_rest
        intro ⟨j, hj⟩
        by_cases hjs : j = s
        · subst hjs; exact hgs0
        · have hjCT : j ∈ C ∪ T₀ := by
            rcases Finset.mem_union.mp hj with hC | hT
            · exact Finset.mem_union_left _ hC
            · exact Finset.mem_union_right _ ((Finset.mem_insert.mp hT).resolve_left hjs)
          exact hzero ⟨j, hjCT⟩
      have hins_valid : insert s T₀ ∈ Valid := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.insert_subset_iff.mpr ⟨hs, hT₀_sub⟩, hli_ins⟩
      have hle := hT₀_max (insert s T₀) hins_valid
      rw [Finset.card_insert_of_notMem hsT] at hle
      omega
  have hle_A : (C ∪ T₀).card ≤ A.card := by
    have h1 := hT₀_li.fintype_card_le_finrank
    simp only [Fintype.card_coe, Module.finrank_pi] at h1
    simpa [Fintype.card_coe] using h1
  have hge_A : A.card ≤ (C ∪ T₀).card := by
    by_contra hlt
    push Not at hlt
    let L : (↥A → ZMod p) →ₗ[ZMod p] (↥(C ∪ T₀) → ZMod p) :=
      { toFun := fun α j => ∑ i : ↥A, α i * M i.1 j.1
        map_add' := fun α β => by ext j; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c α => by ext j; simp [mul_assoc, Finset.mul_sum] }
    have hnotinj : ¬ Function.Injective L := by
      intro hinj
      have hfr := LinearMap.finrank_le_finrank_of_injective hinj
      simp only [Module.finrank_pi, Fintype.card_coe] at hfr
      omega
    have hker : ∃ α : ↥A → ZMod p, α ≠ 0 ∧ L α = 0 := by
      by_contra hnone
      push Not at hnone
      apply hnotinj
      intro α₁ α₂ heq
      have hsub : L (α₁ - α₂) = 0 := by rw [map_sub, heq, sub_self]
      by_contra hne
      exact hnone (α₁ - α₂) (sub_ne_zero.mpr hne) hsub
    rcases hker with ⟨α, hα_ne, hLα⟩
    let φ : (↥A → ZMod p) →ₗ[ZMod p] ZMod p :=
      { toFun := fun v => ∑ i : ↥A, α i * v i
        map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by simp [mul_left_comm, Finset.mul_sum] }
    have hφ_CT : ∀ j : ↥(C ∪ T₀), φ (colA j.1) = 0 := fun j => congr_fun hLα j
    have hφ_span : ∀ v ∈ Submodule.span (ZMod p) (Set.range (fun j : ↥(C ∪ T₀) => colA j.1)), φ v = 0 := by
      intro v hv
      refine Submodule.span_induction ?_ (map_zero φ) (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
        (fun c x _ hx => by rw [map_smul, hx, smul_zero]) hv
      rintro _ ⟨j, rfl⟩
      exact hφ_CT j
    let αFull : Fin n → ZMod p := fun i => if h : i ∈ A then α ⟨i, h⟩ else 0
    have hαFull_ne : αFull ≠ 0 := by
      intro h0
      apply hα_ne; ext i
      have hval := congr_fun h0 i.1
      simp only [αFull, i.2, ↓reduceDIte, Pi.zero_apply] at hval
      exact hval
    have hMT : M.transpose.mulVec αFull = 0 := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
      have hsumA : ∑ i : Fin n, M i j * αFull i = φ (colA j) := by
        have h1 : ∑ i : Fin n, M i j * αFull i = ∑ i ∈ A, M i j * αFull i := by
          symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro i _ hi; simp only [αFull, hi, ↓reduceDIte, mul_zero]
        rw [h1, ← Finset.sum_attach A]
        simp only [φ, LinearMap.coe_mk, colA]
        apply Finset.sum_congr rfl; intro i _
        simp only [αFull, i.2, ↓reduceDIte, mul_comm]
      rw [hsumA]
      by_cases hjC : j ∈ C
      · exact hφ_CT ⟨j, Finset.mem_union_left T₀ hjC⟩
      · by_cases hjJ : j ∈ J
        · simp only [φ, LinearMap.coe_mk, colA]
          apply Finset.sum_eq_zero; intro i _
          simp only [hAJ i.1 i.2 j hjJ, mul_zero]
        · have hjS : j ∈ S := by simp [S, hjC, hjJ]
          exact hφ_span (colA j) (hspan_S j hjS)
    have hdetT0 : M.transpose.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨αFull, hαFull_ne, hMT⟩
    rw [Matrix.det_transpose] at hdetT0
    exact hdet hdetT0
  have hCT_disj : Disjoint C T₀ := by
    rw [Finset.disjoint_left]; intro x hxC hxT
    have hxS := hT₀_sub hxT
    simp only [S, Finset.mem_sdiff, Finset.mem_union] at hxS
    exact hxS.2 (Or.inl hxC)
  have hT₀_card : T₀.card = k := by
    have hu := Finset.card_union_of_disjoint hCT_disj
    omega
  exact ⟨⟨T₀, Finset.mem_powersetCard.mpr ⟨hT₀_sub, hT₀_card⟩⟩, hT₀_li⟩

lemma alice_bob_field_equiv {n p : ℕ} [Fact p.Prime]
    (A C J : Finset (Fin n)) (hCJ : Disjoint C J)
    (hCA : C.card ≤ A.card) (hACS : A.card ≤ C.card + (Finset.univ \ (C ∪ J)).card) :
    let S := Finset.univ \ (C ∪ J)
    let k := A.card - C.card
    ∃ (alice : (Fin n × Fin n → ZMod p) → Finset (Fin n × Fin n) → FieldMsg p S k)
      (bob : (Fin n × Fin n → ZMod p) → Finset (Fin n × Fin n) → FieldMsg p S k → Bool),
      ∀ (r : Fin n × Fin n → ZMod p) (HA HB : Finset (Fin n × Fin n)),
        HA ⊆ A.product (C ∪ S) →
        HB ⊆ (Finset.univ \ A).product (J ∪ S) →
        (bob r HB (alice r HA) = true ↔ (boardMat (HA ∪ HB) r).det ≠ 0) := by
  classical
  intro S k
  let Ac : Finset (Fin n) := Finset.univ \ A
  have hS_disj_C : ∀ x ∈ S, x ∉ C := by
    intro x hx; simp only [S, Finset.mem_sdiff, Finset.mem_union] at hx; exact fun h => hx.2 (Or.inl h)
  have hS_disj_J : ∀ x ∈ S, x ∉ J := by
    intro x hx; simp only [S, Finset.mem_sdiff, Finset.mem_union] at hx; exact fun h => hx.2 (Or.inr h)
  have hCJ_card : C.card + J.card + S.card = n := by
    have hCUJ : (C ∪ J).card = C.card + J.card := Finset.card_union_of_disjoint hCJ
    have hScard : S.card = n - (C ∪ J).card := by
      simp only [S, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hle : (C ∪ J).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (C ∪ J)
    omega
  have hA_le_n : A.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ A
  have hAc_card : Ac.card = n - A.card := by
    simp only [Ac, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hA_card_eq : Fintype.card (↥C ⊕ Fin k) = Fintype.card ↥A := by
    simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega
  let eA : ↥C ⊕ Fin k ≃ ↥A := Fintype.equivOfCardEq hA_card_eq
  have hACS' : A.card ≤ C.card + S.card := hACS
  have hTail_card_eq : Fintype.card ↥Ac = Fintype.card (Fin (S.card - k) ⊕ ↥J) := by
    simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega
  let eTail : ↥Ac ≃ Fin (S.card - k) ⊕ ↥J := Fintype.equivOfCardEq hTail_card_eq
  let eT : ∀ T₀ : ↥(S.powersetCard k), Fin k ≃ ↥T₀.1 := fun T₀ =>
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_fin, Fintype.card_coe]
      exact (Finset.mem_powersetCard.mp T₀.2).2.symm)
  let eRest : ∀ T₀ : ↥(S.powersetCard k), Fin (S.card - k) ≃ ↥(S \ T₀.1) := fun T₀ =>
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_fin, Fintype.card_coe]
      have hsub : T₀.1 ⊆ S := (Finset.mem_powersetCard.mp T₀.2).1
      have hcard : T₀.1.card = k := (Finset.mem_powersetCard.mp T₀.2).2
      symm
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard])
  let colIdx : ↥(S.powersetCard k) → (↥C ⊕ Fin k) → Fin n := fun T₀ y =>
    y.elim Subtype.val (fun a => (eT T₀ a).1)
  let tailCol : ↥(S.powersetCard k) → ↥Ac → Fin n := fun T₀ y =>
    (eTail y).elim (fun b => (eRest T₀ b).1) Subtype.val
  let Pblk : (Fin n × Fin n → ZMod p) → Finset (Fin n × Fin n) → ↥(S.powersetCard k) →
      Matrix (↥C ⊕ Fin k) (↥C ⊕ Fin k) (ZMod p) := fun r HA T₀ x y =>
    boardMat HA r (eA x).1 (colIdx T₀ y)
  let alice : (Fin n × Fin n → ZMod p) → Finset (Fin n × Fin n) → FieldMsg p S k := fun r HA =>
    if h : ∃ T₀ : ↥(S.powersetCard k), (Pblk r HA T₀).det ≠ 0 then
      let T₀ := h.choose
      let Q := (Pblk r HA T₀)⁻¹
      let V : Fin k → Fin (S.card - k) → ZMod p := fun a b =>
        ∑ x : ↥C ⊕ Fin k, Q (Sum.inr a) x * boardMat HA r (eA x).1 (eRest T₀ b).1
      some (T₀, V)
    else
      none
  let buildN : (Fin n × Fin n → ZMod p) → Finset (Fin n × Fin n) → ↥(S.powersetCard k) →
      (Fin k → Fin (S.card - k) → ZMod p) → Matrix (Fin k ⊕ ↥Ac) (Fin k ⊕ ↥Ac) (ZMod p) :=
    fun r HB T₀ V row col =>
      match row, col with
      | Sum.inl a, Sum.inl a' => if a = a' then 1 else 0
      | Sum.inl a, Sum.inr y =>
          match eTail y with
          | Sum.inl b => V a b
          | Sum.inr _ => 0
      | Sum.inr i, Sum.inl a' => boardMat HB r i.1 (eT T₀ a').1
      | Sum.inr i, Sum.inr y => boardMat HB r i.1 (tailCol T₀ y)
  let bob : (Fin n × Fin n → ZMod p) → Finset (Fin n × Fin n) → FieldMsg p S k → Bool := fun r HB msg =>
    match msg with
    | none => false
    | some (T₀, V) => decide ((buildN r HB T₀ V).det ≠ 0)
  refine ⟨alice, bob, fun r HA HB hHA hHB => ?_⟩
  have hM_A : ∀ i ∈ A, ∀ j, boardMat (HA ∪ HB) r i j = boardMat HA r i j := by
    intro i hi j
    simp only [boardMat, Finset.mem_union]
    have hnotHB : (i, j) ∉ HB := fun h => (Finset.mem_sdiff.mp (Finset.mem_product.mp (hHB h)).1).2 hi
    simp [hnotHB]
  have hM_Ac : ∀ i ∉ A, ∀ j, boardMat (HA ∪ HB) r i j = boardMat HB r i j := by
    intro i hi j
    simp only [boardMat, Finset.mem_union]
    have hnotHA : (i, j) ∉ HA := fun h => hi (Finset.mem_product.mp (hHA h)).1
    simp [hnotHA]
  have hM_AJ : ∀ i ∈ A, ∀ j ∈ J, boardMat (HA ∪ HB) r i j = 0 := by
    intro i hi j hj
    rw [hM_A i hi j]
    simp only [boardMat]
    have hnotHA : (i, j) ∉ HA := by
      intro h
      rcases Finset.mem_union.mp (Finset.mem_product.mp (hHA h)).2 with hjC | hjS
      · exact Finset.disjoint_left.mp hCJ hjC hj
      · exact hS_disj_J j hjS hj
    simp [hnotHA]
  have hM_AcC : ∀ i ∉ A, ∀ j ∈ C, boardMat (HA ∪ HB) r i j = 0 := by
    intro i hi j hj
    rw [hM_Ac i hi j]
    simp only [boardMat]
    have hnotHB : (i, j) ∉ HB := by
      intro h
      rcases Finset.mem_union.mp (Finset.mem_product.mp (hHB h)).2 with hjJ | hjS
      · exact Finset.disjoint_left.mp hCJ hj hjJ
      · exact hS_disj_C j hjS hj
    simp [hnotHB]
  by_cases hex : ∃ T₀ : ↥(S.powersetCard k), (Pblk r HA T₀).det ≠ 0
  ·
    set T₀ := hex.choose
    have hPdet : (Pblk r HA T₀).det ≠ 0 := hex.choose_spec
    set Q := (Pblk r HA T₀)⁻¹
    set V : Fin k → Fin (S.card - k) → ZMod p := fun a b =>
      ∑ x : ↥C ⊕ Fin k, Q (Sum.inr a) x * boardMat HA r (eA x).1 (eRest T₀ b).1
    have halice : alice r HA = some (T₀, V) := by simp only [alice, hex, ↓reduceDIte, T₀, Q, V]
    rw [halice]
    simp only [bob, decide_eq_true_eq]
    have hT₀_sub : T₀.1 ⊆ S := (Finset.mem_powersetCard.mp T₀.2).1
    let rowFn : (↥C ⊕ Fin k) ⊕ ↥Ac → Fin n := fun s =>
      s.elim (fun x => (eA x).1) Subtype.val
    have hrowFn_inj : Function.Injective rowFn := by
      intro s₁ s₂ heq
      rcases s₁ with x₁ | i₁ <;> rcases s₂ with x₂ | i₂
      · exact congr_arg Sum.inl (eA.injective (Subtype.ext heq))
      · dsimp only [rowFn, Sum.elim_inl, Sum.elim_inr] at heq
        exfalso; exact (Finset.mem_sdiff.mp i₂.2).2 (heq ▸ (eA x₁).2)
      · dsimp only [rowFn, Sum.elim_inl, Sum.elim_inr] at heq
        exfalso; exact (Finset.mem_sdiff.mp i₁.2).2 (heq.symm ▸ (eA x₂).2)
      · exact congr_arg Sum.inr (Subtype.ext heq)
    let eRow : (↥C ⊕ Fin k) ⊕ ↥Ac ≃ Fin n :=
      Equiv.ofBijective rowFn (by
        have hcard : Fintype.card ((↥C ⊕ Fin k) ⊕ ↥Ac) = Fintype.card (Fin n) := by
          simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega
        exact (Fintype.bijective_iff_injective_and_card rowFn).mpr ⟨hrowFn_inj, hcard⟩)
    let colFn : (↥C ⊕ Fin k) ⊕ ↥Ac → Fin n := fun s =>
      s.elim (colIdx T₀) (tailCol T₀)
    have hcolFn_inj : Function.Injective colFn := by
      intro s₁ s₂ heq
      rcases s₁ with (c₁ | a₁) | y₁ <;> rcases s₂ with (c₂ | a₂) | y₂
      · exact congr_arg (Sum.inl ∘ Sum.inl) (Subtype.ext heq)
      · dsimp only [colFn, colIdx, Sum.elim_inl, Sum.elim_inr] at heq
        exfalso; exact hS_disj_C _ (hT₀_sub (eT T₀ a₂).2) (heq ▸ c₁.2)
      · exfalso
        dsimp only [colFn, colIdx, tailCol, Sum.elim_inl, Sum.elim_inr] at heq
        rcases h1 : eTail y₂ with b₂ | j₂
        · rw [h1] at heq; dsimp only [Sum.elim_inl] at heq
          exact hS_disj_C _ (Finset.mem_sdiff.mp (eRest T₀ b₂).2).1 (heq ▸ c₁.2)
        · rw [h1] at heq; dsimp only [Sum.elim_inr] at heq
          exact Finset.disjoint_left.mp hCJ c₁.2 (heq ▸ j₂.2)
      · dsimp only [colFn, colIdx, Sum.elim_inl, Sum.elim_inr] at heq
        exfalso; exact hS_disj_C _ (hT₀_sub (eT T₀ a₁).2) (heq.symm ▸ c₂.2)
      · exact congr_arg (Sum.inl ∘ Sum.inr) ((eT T₀).injective (Subtype.ext heq))
      · exfalso
        dsimp only [colFn, colIdx, tailCol, Sum.elim_inl, Sum.elim_inr] at heq
        rcases h1 : eTail y₂ with b₂ | j₂
        · rw [h1] at heq; dsimp only [Sum.elim_inl] at heq
          exact (Finset.mem_sdiff.mp (eRest T₀ b₂).2).2 (heq ▸ (eT T₀ a₁).2)
        · rw [h1] at heq; dsimp only [Sum.elim_inr] at heq
          exact hS_disj_J _ (hT₀_sub (eT T₀ a₁).2) (heq ▸ j₂.2)
      · exfalso
        dsimp only [colFn, colIdx, tailCol, Sum.elim_inl, Sum.elim_inr] at heq
        rcases h1 : eTail y₁ with b₁ | j₁
        · rw [h1] at heq; dsimp only [Sum.elim_inl] at heq
          exact hS_disj_C _ (Finset.mem_sdiff.mp (eRest T₀ b₁).2).1 (heq.symm ▸ c₂.2)
        · rw [h1] at heq; dsimp only [Sum.elim_inr] at heq
          exact Finset.disjoint_left.mp hCJ c₂.2 (heq.symm ▸ j₁.2)
      · exfalso
        dsimp only [colFn, colIdx, tailCol, Sum.elim_inl, Sum.elim_inr] at heq
        rcases h1 : eTail y₁ with b₁ | j₁
        · rw [h1] at heq; dsimp only [Sum.elim_inl] at heq
          exact (Finset.mem_sdiff.mp (eRest T₀ b₁).2).2 (heq.symm ▸ (eT T₀ a₂).2)
        · rw [h1] at heq; dsimp only [Sum.elim_inr] at heq
          exact hS_disj_J _ (hT₀_sub (eT T₀ a₂).2) (heq.symm ▸ j₁.2)
      · apply congr_arg Sum.inr
        apply eTail.injective
        dsimp only [colFn, tailCol, Sum.elim_inr] at heq
        rcases h1 : eTail y₁ with b₁ | j₁ <;> rcases h2 : eTail y₂ with b₂ | j₂
        · rw [h1, h2] at heq; dsimp only [Sum.elim_inl] at heq
          exact congr_arg Sum.inl ((eRest T₀).injective (Subtype.ext heq))
        · rw [h1, h2] at heq; dsimp only [Sum.elim_inl, Sum.elim_inr] at heq
          exfalso; exact hS_disj_J _ (Finset.mem_sdiff.mp (eRest T₀ b₁).2).1 (heq ▸ j₂.2)
        · rw [h1, h2] at heq; dsimp only [Sum.elim_inl, Sum.elim_inr] at heq
          exfalso; exact hS_disj_J _ (Finset.mem_sdiff.mp (eRest T₀ b₂).2).1 (heq.symm ▸ j₁.2)
        · rw [h1, h2] at heq; dsimp only [Sum.elim_inr] at heq
          exact congr_arg Sum.inr (Subtype.ext heq)
    let eCol : (↥C ⊕ Fin k) ⊕ ↥Ac ≃ Fin n :=
      Equiv.ofBijective colFn (by
        have hcard : Fintype.card ((↥C ⊕ Fin k) ⊕ ↥Ac) = Fintype.card (Fin n) := by
          simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega
        exact (Fintype.bijective_iff_injective_and_card colFn).mpr ⟨hcolFn_inj, hcard⟩)
    let M_assoc : Matrix ((↥C ⊕ Fin k) ⊕ ↥Ac) ((↥C ⊕ Fin k) ⊕ ↥Ac) (ZMod p) :=
      (boardMat (HA ∪ HB) r).submatrix eRow eCol
    let L_assoc : Matrix ((↥C ⊕ Fin k) ⊕ ↥Ac) ((↥C ⊕ Fin k) ⊕ ↥Ac) (ZMod p) :=
      Matrix.fromBlocks Q 0 0 1
    have hQP : Q * Pblk r HA T₀ = 1 :=
      Matrix.nonsing_inv_mul (Pblk r HA T₀) (isUnit_iff_ne_zero.mpr hPdet)
    have hQdet : Q.det ≠ 0 := by
      intro h0
      have h1 : (Q * Pblk r HA T₀).det = 1 := by rw [hQP, Matrix.det_one]
      rw [Matrix.det_mul, h0, zero_mul] at h1
      exact zero_ne_one h1
    have hLdet : L_assoc.det ≠ 0 := by
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
      exact hQdet
    let W : Matrix (↥C ⊕ (Fin k ⊕ ↥Ac)) (↥C ⊕ (Fin k ⊕ ↥Ac)) (ZMod p) :=
      (L_assoc * M_assoc).submatrix (Equiv.sumAssoc ↥C (Fin k) ↥Ac).symm (Equiv.sumAssoc ↥C (Fin k) ↥Ac).symm
    let U : Matrix ↥C (Fin k ⊕ ↥Ac) (ZMod p) := fun c col => W (Sum.inl c) (Sum.inr col)
    have hW_blocks : W = Matrix.fromBlocks (1 : Matrix ↥C ↥C (ZMod p)) U 0 (buildN r HB T₀ V) := by
      have hLM_inl_inl : ∀ x y : ↥C ⊕ Fin k, (L_assoc * M_assoc) (Sum.inl x) (Sum.inl y) =
          (1 : Matrix (↥C ⊕ Fin k) (↥C ⊕ Fin k) (ZMod p)) x y := by
        intro x y
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        have hright : ∑ z : ↥Ac, L_assoc (Sum.inl x) (Sum.inr z) * M_assoc (Sum.inr z) (Sum.inl y) = 0 := by
          apply Finset.sum_eq_zero; intro z _; simp [L_assoc]
        rw [hright, add_zero]
        have hleft : ∑ z : ↥C ⊕ Fin k, L_assoc (Sum.inl x) (Sum.inl z) * M_assoc (Sum.inl z) (Sum.inl y) =
            (Q * Pblk r HA T₀) x y := by
          rw [Matrix.mul_apply]
          apply Finset.sum_congr rfl; intro z _
          congr 1
          change boardMat (HA ∪ HB) r (eA z).1 (colIdx T₀ y) = boardMat HA r (eA z).1 (colIdx T₀ y)
          exact hM_A (eA z).1 (eA z).2 (colIdx T₀ y)
        rw [hleft, hQP]
      have hLM_inl_inr : ∀ (a : Fin k) (y : ↥Ac),
          (L_assoc * M_assoc) (Sum.inl (Sum.inr a)) (Sum.inr y) =
            match eTail y with
            | Sum.inl b => V a b
            | Sum.inr _ => 0 := by
        intro a y
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        have hright : ∑ z : ↥Ac, L_assoc (Sum.inl (Sum.inr a)) (Sum.inr z) * M_assoc (Sum.inr z) (Sum.inr y) = 0 := by
          apply Finset.sum_eq_zero; intro z _; simp [L_assoc]
        rw [hright, add_zero]
        rcases hy : eTail y with b | j
        · simp only [V]
          apply Finset.sum_congr rfl; intro z _
          congr 1
          change boardMat (HA ∪ HB) r (eA z).1 (tailCol T₀ y) = boardMat HA r (eA z).1 (eRest T₀ b).1
          rw [hM_A (eA z).1 (eA z).2]
          simp [tailCol, hy]
        · apply Finset.sum_eq_zero; intro z _
          have hzero : M_assoc (Sum.inl z) (Sum.inr y) = 0 := by
            change boardMat (HA ∪ HB) r (eA z).1 (tailCol T₀ y) = 0
            have htj : tailCol T₀ y = j.1 := by simp [tailCol, hy]
            rw [htj]
            exact hM_AJ (eA z).1 (eA z).2 j.1 j.2
          rw [hzero, mul_zero]
      have hLM_inr : ∀ (i : ↥Ac) (col : (↥C ⊕ Fin k) ⊕ ↥Ac),
          (L_assoc * M_assoc) (Sum.inr i) col = M_assoc (Sum.inr i) col := by
        intro i col
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        have hleft : ∑ z : ↥C ⊕ Fin k, L_assoc (Sum.inr i) (Sum.inl z) * M_assoc (Sum.inl z) col = 0 := by
          apply Finset.sum_eq_zero; intro z _; simp [L_assoc]
        rw [hleft, zero_add]
        simp only [L_assoc, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ext row col
      rcases row with c | (a | i) <;> rcases col with c' | (a' | y)
      ·
        change (L_assoc * M_assoc) (Sum.inl (Sum.inl c)) (Sum.inl (Sum.inl c')) = _
        rw [hLM_inl_inl]
        simp [Matrix.one_apply]
      ·
        rfl
      ·
        rfl
      ·
        change (L_assoc * M_assoc) (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inl c')) = 0
        rw [hLM_inl_inl]
        simp
      ·
        change (L_assoc * M_assoc) (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inr a')) = buildN r HB T₀ V (Sum.inl a) (Sum.inl a')
        rw [hLM_inl_inl]
        simp [buildN, Matrix.one_apply]
      ·
        change (L_assoc * M_assoc) (Sum.inl (Sum.inr a)) (Sum.inr y) = buildN r HB T₀ V (Sum.inl a) (Sum.inr y)
        exact hLM_inl_inr a y
      ·
        change (L_assoc * M_assoc) (Sum.inr i) (Sum.inl (Sum.inl c')) = 0
        rw [hLM_inr]
        change boardMat (HA ∪ HB) r i.1 c'.1 = 0
        exact hM_AcC i.1 (Finset.mem_sdiff.mp i.2).2 c'.1 c'.2
      ·
        change (L_assoc * M_assoc) (Sum.inr i) (Sum.inl (Sum.inr a')) = buildN r HB T₀ V (Sum.inr i) (Sum.inl a')
        rw [hLM_inr]
        change boardMat (HA ∪ HB) r i.1 (eT T₀ a').1 = boardMat HB r i.1 (eT T₀ a').1
        exact hM_Ac i.1 (Finset.mem_sdiff.mp i.2).2 (eT T₀ a').1
      ·
        change (L_assoc * M_assoc) (Sum.inr i) (Sum.inr y) = buildN r HB T₀ V (Sum.inr i) (Sum.inr y)
        rw [hLM_inr]
        change boardMat (HA ∪ HB) r i.1 (tailCol T₀ y) = boardMat HB r i.1 (tailCol T₀ y)
        exact hM_Ac i.1 (Finset.mem_sdiff.mp i.2).2 (tailCol T₀ y)
    have hW_det : W.det = (buildN r HB T₀ V).det := by
      rw [hW_blocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    have hW_det2 : W.det = L_assoc.det * M_assoc.det := by
      simp only [W, Matrix.det_submatrix_equiv_self, Matrix.det_mul]
    have hN_iff_M : (buildN r HB T₀ V).det ≠ 0 ↔ M_assoc.det ≠ 0 := by
      rw [← hW_det, hW_det2]
      constructor
      · intro h h0; exact h (by simp [h0])
      · intro h; exact mul_ne_zero hLdet h
    rw [hN_iff_M]
    exact det_submatrix_ne_zero_iff (boardMat (HA ∪ HB) r) eRow eCol
  ·
    have halice : alice r HA = none := by simp only [alice, hex, ↓reduceDIte]
    rw [halice]
    simp only [bob, Bool.false_eq_true, false_iff]
    intro hdet
    rcases exists_pivot_subset_of_det_ne_zero A C J hCJ hCA (boardMat (HA ∪ HB) r) hM_AJ hM_AcC hdet
      with ⟨T₀, hli⟩
    apply hex
    refine ⟨T₀, ?_⟩
    intro hP0
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hP0 with ⟨v, hv_ne, hv_mul⟩
    have hT₀_sub : T₀.1 ⊆ S := (Finset.mem_powersetCard.mp T₀.2).1
    have hcolCT_mem : ∀ y : ↥C ⊕ Fin k, colIdx T₀ y ∈ C ∪ T₀.1 := by
      rintro (c | a)
      · exact Finset.mem_union_left _ c.2
      · exact Finset.mem_union_right _ (eT T₀ a).2
    let colCT : ↥C ⊕ Fin k → ↥(C ∪ T₀.1) := fun y => ⟨colIdx T₀ y, hcolCT_mem y⟩
    have hcolCT_inj : Function.Injective colCT := by
      rintro (c₁ | a₁) (c₂ | a₂) heq
      · have hv := congr_arg Subtype.val heq
        exact congr_arg Sum.inl (Subtype.ext hv)
      · have hv := congr_arg Subtype.val heq
        dsimp only [colCT, colIdx, Sum.elim_inl, Sum.elim_inr] at hv
        exfalso; exact hS_disj_C _ (hT₀_sub (eT T₀ a₂).2) (hv ▸ c₁.2)
      · have hv := congr_arg Subtype.val heq
        dsimp only [colCT, colIdx, Sum.elim_inl, Sum.elim_inr] at hv
        exfalso; exact hS_disj_C _ (hT₀_sub (eT T₀ a₁).2) (hv.symm ▸ c₂.2)
      · have hv := congr_arg Subtype.val heq
        exact congr_arg Sum.inr ((eT T₀).injective (Subtype.ext hv))
    have hcolCT_bij : Function.Bijective colCT := by
      have hCT_disj : Disjoint C T₀.1 := by
        rw [Finset.disjoint_left]; intro x hxC hxT; exact hS_disj_C x (hT₀_sub hxT) hxC
      have hcard : Fintype.card (↥C ⊕ Fin k) = Fintype.card ↥(C ∪ T₀.1) := by
        simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin,
          Finset.card_union_of_disjoint hCT_disj, (Finset.mem_powersetCard.mp T₀.2).2]
        rfl
      exact (Fintype.bijective_iff_injective_and_card colCT).mpr ⟨hcolCT_inj, hcard⟩
    let eColCT : ↥C ⊕ Fin k ≃ ↥(C ∪ T₀.1) := Equiv.ofBijective colCT hcolCT_bij
    let g : ↥(C ∪ T₀.1) → ZMod p := fun j => v (eColCT.symm j)
    have hg_sum : ∑ j : ↥(C ∪ T₀.1), g j • (fun i : ↥A => boardMat (HA ∪ HB) r i.1 j.1) = 0 := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← Equiv.sum_comp eColCT]
      have hxi := congr_fun hv_mul (eA.symm i)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Pblk] at hxi
      have hmatch : ∑ y : ↥C ⊕ Fin k, g (eColCT y) * boardMat (HA ∪ HB) r i.1 (eColCT y).1 =
          ∑ y : ↥C ⊕ Fin k, boardMat HA r (eA (eA.symm i)).1 (colIdx T₀ y) * v y := by
        apply Finset.sum_congr rfl; intro y _
        have hg_eq : g (eColCT y) = v y := by simp [g]
        have hcol_eq : (eColCT y).1 = colIdx T₀ y := rfl
        rw [hg_eq, hcol_eq, Equiv.apply_symm_apply, hM_A i.1 i.2, mul_comm]
      rw [hmatch]; exact hxi
    have hg0 := (Fintype.linearIndependent_iff.mp hli) g hg_sum
    apply hv_ne
    ext y
    have := hg0 (eColCT y)
    simpa [g] using this

lemma foldl_range_const {α : Type*} (f : α → α) (a : α) :
    ∀ d : ℕ, (List.range d).foldl (fun h _ => f h) a = (f^[d]) a
  | 0 => rfl
  | d + 1 => by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        foldl_range_const f a d, Function.iterate_succ_apply']

def stepAux (stop : List Bool → Option Bool) (oracle : List Bool → Bool) (h : List Bool) : List Bool :=
  if (stop h).isSome then h else h ++ [oracle h]

lemma stepAux_of_isSome (stop : List Bool → Option Bool) (oracle : List Bool → Bool) (h : List Bool)
    (hs : (stop h).isSome = true) : stepAux stop oracle h = h := by
  simp [stepAux, hs]

lemma iterate_stepAux_of_isSome (stop : List Bool → Option Bool) (oracle : List Bool → Bool) (s : ℕ)
    (hs : (stop ((stepAux stop oracle)^[s] [])).isSome = true) :
    ∀ k : ℕ, (stepAux stop oracle)^[s + k] [] = (stepAux stop oracle)^[s] []
  | 0 => rfl
  | k + 1 => by
      rw [← Nat.add_assoc, Function.iterate_succ_apply', iterate_stepAux_of_isSome stop oracle s hs k]
      exact stepAux_of_isSome stop oracle _ hs

lemma length_stepAux_ge (stop : List Bool → Option Bool) (oracle : List Bool → Bool) (h : List Bool) :
    h.length ≤ (stepAux stop oracle h).length := by
  unfold stepAux
  split_ifs <;> simp

lemma length_iterate_stepAux_mono (stop : List Bool → Option Bool) (oracle : List Bool → Bool)
    {s k : ℕ} (hsk : s ≤ k) :
    ((stepAux stop oracle)^[s] []).length ≤ ((stepAux stop oracle)^[k] []).length := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hsk
  induction r with
  | zero => simp
  | succ r ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      exact (ih (Nat.le_add_right s r)).trans (length_stepAux_ge stop oracle _)

lemma length_iterate_stepAux_of_not_isSome (stop : List Bool → Option Bool) (oracle : List Bool → Bool) :
    ∀ s : ℕ, (stop ((stepAux stop oracle)^[s] [])).isSome = false →
      ((stepAux stop oracle)^[s] []).length = s
  | 0, _ => rfl
  | s + 1, hfalse => by
      have hprev : (stop ((stepAux stop oracle)^[s] [])).isSome = false := by
        cases h : (stop ((stepAux stop oracle)^[s] [])).isSome
        · rfl
        · have heq := iterate_stepAux_of_isSome stop oracle s h 1
          rw [heq] at hfalse
          rw [h] at hfalse
          cases hfalse
      have hlen := length_iterate_stepAux_of_not_isSome stop oracle s hprev
      rw [Function.iterate_succ_apply']
      simp [stepAux, hprev, hlen]

lemma trueHist_eq_run_of_len_le (stop : List Bool → Option Bool) (oracle : List Bool → Bool)
    (B d : ℕ) (hlen : ((stepAux stop oracle)^[d] []).length ≤ B) :
    (stepAux stop oracle)^[min B d] [] = (stepAux stop oracle)^[d] [] := by
  by_cases hBd : d ≤ B
  · rw [Nat.min_eq_right hBd]
  · push Not at hBd
    rw [Nat.min_eq_left (le_of_lt hBd)]
    have hstopped : (stop ((stepAux stop oracle)^[B] [])).isSome = true := by
      cases h : (stop ((stepAux stop oracle)^[B] [])).isSome
      · exfalso
        have hlenB := length_iterate_stepAux_of_not_isSome stop oracle B h
        have hlenB1 : ((stepAux stop oracle)^[B + 1] []).length = B + 1 := by
          rw [Function.iterate_succ_apply']
          simp [stepAux, h, hlenB]
        have hmono := length_iterate_stepAux_mono stop oracle (show B + 1 ≤ d by omega)
        omega
      · rfl
    have hsub : B + (d - B) = d := Nat.add_sub_of_le (le_of_lt hBd)
    calc (stepAux stop oracle)^[B] []
        = (stepAux stop oracle)^[B + (d - B)] [] :=
            (iterate_stepAux_of_isSome stop oracle B hstopped (d - B)).symm
      _ = (stepAux stop oracle)^[d] [] := by rw [hsub]

lemma trueHist_eq_run_of_stopped (stop : List Bool → Option Bool) (oracle : List Bool → Bool)
    (B d : ℕ) (hs : (stop ((stepAux stop oracle)^[min B d] [])).isSome = true) :
    (stepAux stop oracle)^[min B d] [] = (stepAux stop oracle)^[d] [] := by
  have hle : min B d ≤ d := Nat.min_le_right B d
  have hsub : min B d + (d - min B d) = d := Nat.add_sub_of_le hle
  calc (stepAux stop oracle)^[min B d] []
      = (stepAux stop oracle)^[min B d + (d - min B d)] [] :=
          (iterate_stepAux_of_isSome stop oracle (min B d) hs (d - min B d)).symm
    _ = (stepAux stop oracle)^[d] [] := by rw [hsub]

def simHist {m t : ℕ} {Ω M : Type*} (d : ℕ) (proj : Ω → Fin t)
    (stop : Fin t → List Bool → Option Bool)
    (alice : Ω → List Bool → Finset (Fin m) → M)
    (bob : Ω → List Bool → Finset (Fin m) → M → Bool)
    (ω : Ω) (X Y : Finset (Fin m)) : ℕ → List Bool
  | 0 => []
  | s + 1 =>
      let h := simHist d proj stop alice bob ω X Y s
      if (stop (proj ω) h).isSome ∨ d ≤ s then h
      else h ++ [bob ω h Y (alice ω h X)]

def simProt {m t : ℕ} {Ω M : Type*} (B d : ℕ) (m₀ : M) (proj : Ω → Fin t)
    (stop : Fin t → List Bool → Option Bool)
    (alice : Ω → List Bool → Finset (Fin m) → M)
    (bob : Ω → List Bool → Finset (Fin m) → M → Bool)
    (ω : Ω) (X Y : Finset (Fin m)) : Fin B → M × Bool :=
  fun i =>
    let h := simHist d proj stop alice bob ω X Y i.1
    if (stop (proj ω) h).isSome ∨ d ≤ i.1 then (m₀, false)
    else
      let msg := alice ω h X
      (msg, bob ω h Y msg)

def recHist {t : ℕ} {Ω M : Type*} (B d : ℕ) (proj : Ω → Fin t)
    (stop : Fin t → List Bool → Option Bool)
    (ω : Ω) (τ : Fin B → M × Bool) : ℕ → List Bool
  | 0 => []
  | s + 1 =>
      let h := recHist B d proj stop ω τ s
      if hs : s < B then
        if (stop (proj ω) h).isSome ∨ d ≤ s then h
        else h ++ [(τ ⟨s, hs⟩).2]
      else h

lemma recHist_simProt {m t : ℕ} {Ω M : Type*} (B d : ℕ) (m₀ : M) (proj : Ω → Fin t)
    (stop : Fin t → List Bool → Option Bool)
    (alice : Ω → List Bool → Finset (Fin m) → M)
    (bob : Ω → List Bool → Finset (Fin m) → M → Bool)
    (ω : Ω) (X Y : Finset (Fin m)) :
    ∀ s ≤ B, recHist B d proj stop ω (simProt B d m₀ proj stop alice bob ω X Y) s =
      simHist d proj stop alice bob ω X Y s
  | 0, _ => rfl
  | s + 1, hsB => by
      have hs : s < B := Nat.lt_of_succ_le hsB
      have ih := recHist_simProt B d m₀ proj stop alice bob ω X Y s (le_of_lt hs)
      simp only [recHist, simHist, hs, ↓reduceDIte, ih]
      split_ifs with hcond
      · rfl
      · simp only [simProt, hcond, ↓reduceIte]

lemma simProt_rect {m t : ℕ} {Ω M : Type*} (B d : ℕ) (m₀ : M) (proj : Ω → Fin t)
    (stop : Fin t → List Bool → Option Bool)
    (alice : Ω → List Bool → Finset (Fin m) → M)
    (bob : Ω → List Bool → Finset (Fin m) → M → Bool)
    (ω : Ω) (X Y X' Y' : Finset (Fin m))
    (heq : simProt B d m₀ proj stop alice bob ω X Y = simProt B d m₀ proj stop alice bob ω X' Y') :
    simProt B d m₀ proj stop alice bob ω X Y' = simProt B d m₀ proj stop alice bob ω X Y := by
  have hhist_eq : ∀ s ≤ B,
      simHist d proj stop alice bob ω X' Y' s = simHist d proj stop alice bob ω X Y s := by
    intro s hs
    rw [← recHist_simProt B d m₀ proj stop alice bob ω X' Y' s hs,
      ← recHist_simProt B d m₀ proj stop alice bob ω X Y s hs, heq]
  have hstep_agree : ∀ (i : Fin B),
      let h := simHist d proj stop alice bob ω X Y i.1
      ¬ ((stop (proj ω) h).isSome ∨ d ≤ i.1) →
      bob ω h Y' (alice ω h X) = bob ω h Y (alice ω h X) := by
    intro i h hnot
    have hi := congr_fun heq i
    have hh' : simHist d proj stop alice bob ω X' Y' i.1 = h := hhist_eq i.1 (le_of_lt i.2)
    have hnot' : ¬ ((stop (proj ω) (simHist d proj stop alice bob ω X Y i.1)).isSome = true ∨ d ≤ i.1) := hnot
    simp only [simProt, hh', hnot, hnot', ↓reduceIte] at hi
    rcases Prod.mk.inj hi with ⟨hmsg, hbit⟩
    change alice ω h X = alice ω h X' at hmsg
    change bob ω h Y (alice ω h X) = bob ω h Y' (alice ω h X') at hbit
    rw [← hmsg] at hbit
    exact hbit.symm
  have hhist_cross : ∀ s ≤ B,
      simHist d proj stop alice bob ω X Y' s = simHist d proj stop alice bob ω X Y s := by
    intro s hs
    induction s with
    | zero => rfl
    | succ s ih =>
        have hs' : s < B := Nat.lt_of_succ_le hs
        have hih := ih (le_of_lt hs')
        simp only [simHist, hih]
        split_ifs with hcond
        · rfl
        · rw [hstep_agree ⟨s, hs'⟩ hcond]
  funext i
  have hh := hhist_cross i.1 (le_of_lt i.2)
  simp only [simProt, hh]
  split_ifs with hcond
  · rfl
  · rw [hstep_agree i hcond]

lemma simHist_eq_true_of_good {m t : ℕ} {Ω M : Type*} (B d : ℕ) (proj : Ω → Fin t)
    (stop : Fin t → List Bool → Option Bool)
    (oracle : Fin t → Finset (Fin m) → Finset (Fin m) → List Bool → Bool)
    (alice : Ω → List Bool → Finset (Fin m) → M)
    (bob : Ω → List Bool → Finset (Fin m) → M → Bool)
    (ω : Ω) (X Y : Finset (Fin m))
    (hgood : ∀ i : Fin B, i.1 < d →
      let h := (stepAux (stop (proj ω)) (oracle (proj ω) X Y))^[i.1] []
      (stop (proj ω) h).isSome = false →
      bob ω h Y (alice ω h X) = oracle (proj ω) X Y h) :
    ∀ s ≤ B, simHist d proj stop alice bob ω X Y s =
      (stepAux (stop (proj ω)) (oracle (proj ω) X Y))^[min s d] []
  | 0, _ => rfl
  | s + 1, hsB => by
      have hs : s < B := Nat.lt_of_succ_le hsB
      have ih := simHist_eq_true_of_good B d proj stop oracle alice bob ω X Y hgood s (le_of_lt hs)
      simp only [simHist, ih]
      by_cases hds : d ≤ s
      · have hmin2 : min (s + 1) d = d := Nat.min_eq_right (Nat.le_succ_of_le hds)
        simp [hds, hmin2]
      · push Not at hds
        have hmin1 : min s d = s := Nat.min_eq_left (le_of_lt hds)
        have hmin2 : min (s + 1) d = s + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hds)
        rw [hmin1, hmin2, Function.iterate_succ_apply']
        cases hst : (stop (proj ω) ((stepAux (stop (proj ω)) (oracle (proj ω) X Y))^[s] [])).isSome
        · have hnot : ¬ (false = true ∨ d ≤ s) := by simp [not_le.mpr hds]
          simp only [stepAux, hst, Bool.false_eq_true, false_or, not_le.mpr hds, ↓reduceIte]
          have hg := hgood ⟨s, hs⟩ hds hst
          exact congr_arg (fun b => (stepAux (stop (proj ω)) (oracle (proj ω) X Y))^[s] [] ++ [b]) hg
        · simp [stepAux, hst]

lemma markov_48 {t b : ℕ} (f : Fin t → ℕ) (havg : ∑ w : Fin t, f w ≤ t * b) :
    48 * (Finset.univ.filter (fun w : Fin t => 48 * b < f w)).card ≤ t := by
  by_cases hb : b = 0
  · subst hb
    simp only [mul_zero] at havg ⊢
    have hzero : ∀ w : Fin t, f w = 0 := by
      intro w
      have hle : f w ≤ ∑ u : Fin t, f u := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
      omega
    have hempty : (Finset.univ.filter (fun w : Fin t => 0 < f w)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _
      simp [hzero w]
    simp [hempty]
  · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb
    have hsum : (Finset.univ.filter (fun w : Fin t => 48 * b < f w)).card * (48 * b) ≤
        ∑ w : Fin t, f w := by
      calc (Finset.univ.filter (fun w : Fin t => 48 * b < f w)).card * (48 * b)
          = ∑ _w ∈ Finset.univ.filter (fun w : Fin t => 48 * b < f w), (48 * b) := by
              rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ w ∈ Finset.univ.filter (fun w : Fin t => 48 * b < f w), f w := by
              apply Finset.sum_le_sum; intro w hw
              exact le_of_lt (Finset.mem_filter.mp hw).2
        _ ≤ ∑ w : Fin t, f w :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hmul : (48 * (Finset.univ.filter (fun w : Fin t => 48 * b < f w)).card) * b ≤ t * b := by
      calc (48 * (Finset.univ.filter (fun w : Fin t => 48 * b < f w)).card) * b
          = (Finset.univ.filter (fun w : Fin t => 48 * b < f w)).card * (48 * b) := by ring
        _ ≤ ∑ w : Fin t, f w := hsum
        _ ≤ t * b := havg
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pos_of_ne_zero hb)

lemma field_card_pow_bound (n b z r p : ℕ) (hz : 1 ≤ z) (hp : 1 ≤ p)
    (hp_le : p ≤ 2 * (2304 * n * (b + 1) + 1)) :
    ((1 + z * p ^ r) * 2) ^ (48 * b) ≤
      2 ^ (672 * b * (1 + Nat.clog 2 z + r * Nat.clog 2 (2 + n * (b + 1)))) := by
  set L := Nat.clog 2 (2 + n * (b + 1))
  have hL_ge : 2 + n * (b + 1) ≤ 2 ^ L := Nat.le_pow_clog (by omega) _
  have hL_pos : 1 ≤ L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    rw [hL0, pow_zero] at hL_ge
    omega
  have hp_pow : p ≤ 2 ^ (14 * L) := by
    have h1 : p ≤ 2 ^ 13 * (2 + n * (b + 1)) := by
      have hmul : 2 * (2304 * n * (b + 1) + 1) = 4608 * (n * (b + 1)) + 2 := by ring
      omega
    have h2 : p ≤ 2 ^ 13 * 2 ^ L := h1.trans (Nat.mul_le_mul_left _ hL_ge)
    rw [← pow_add] at h2
    have h3 : 13 + L ≤ 14 * L := by omega
    exact h2.trans (Nat.pow_le_pow_right (by omega) h3)
  have hpr : p ^ r ≤ 2 ^ (14 * r * L) := by
    calc p ^ r ≤ (2 ^ (14 * L)) ^ r := Nat.pow_le_pow_left hp_pow r
      _ = 2 ^ (14 * L * r) := (pow_mul 2 (14 * L) r).symm
      _ = 2 ^ (14 * r * L) := by ring_nf
  have hz_pow : z ≤ 2 ^ Nat.clog 2 z := Nat.le_pow_clog (by omega) z
  have hbase : (1 + z * p ^ r) * 2 ≤ 2 ^ (14 * (1 + Nat.clog 2 z + r * L)) := by
    have hzp : 1 ≤ z * p ^ r := Nat.mul_pos hz (Nat.pow_pos hp)
    have h1 : 1 + z * p ^ r ≤ 2 * (z * p ^ r) := by omega
    calc (1 + z * p ^ r) * 2
        ≤ (2 * (z * p ^ r)) * 2 := Nat.mul_le_mul_right 2 h1
      _ = 2 ^ 2 * z * p ^ r := by ring
      _ ≤ 2 ^ 2 * 2 ^ Nat.clog 2 z * 2 ^ (14 * r * L) := by
            apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hz_pow) hpr
      _ = 2 ^ (2 + Nat.clog 2 z + 14 * r * L) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (14 * (1 + Nat.clog 2 z + r * L)) := by
            apply Nat.pow_le_pow_right (by omega)
            have : 14 * r * L = 14 * (r * L) := by ring
            omega
  calc ((1 + z * p ^ r) * 2) ^ (48 * b)
      ≤ (2 ^ (14 * (1 + Nat.clog 2 z + r * L))) ^ (48 * b) := Nat.pow_le_pow_left hbase _
    _ = 2 ^ (14 * (1 + Nat.clog 2 z + r * L) * (48 * b)) := (pow_mul _ _ _).symm
    _ = 2 ^ (672 * b * (1 + Nat.clog 2 z + r * L)) := by ring_nf

lemma sim_protocol_lower {m b d t K Rcard : ℕ} {Ω M : Type*}
    [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    [Fintype M] [DecidableEq M] [Nonempty M]
    (proj : Ω → Fin t)
    (hproj_fib : ∀ w : Fin t, (Finset.univ.filter (fun ω : Ω => proj ω = w)).card = Rcard)
    (stop : Fin t → List Bool → Option Bool)
    (oracle : Fin t → Finset (Fin m) → Finset (Fin m) → List Bool → Bool)
    (alice : Ω → List Bool → Finset (Fin m) → M)
    (bob : Ω → List Bool → Finset (Fin m) → M → Bool)
    (herr0 : ∀ X Y : Finset (Fin m), Disjoint X Y →
      2 * t ≤ 3 * (Finset.univ.filter (fun w : Fin t =>
        stop w ((stepAux (stop w) (oracle w X Y))^[d] []) = some false)).card)
    (herr1 : ∀ X Y : Finset (Fin m), ¬ Disjoint X Y →
      2 * t ≤ 3 * (Finset.univ.filter (fun w : Fin t =>
        stop w ((stepAux (stop w) (oracle w X Y))^[d] []) = some true)).card)
    (hcost : ∀ X Y : Finset (Fin m), Disjoint X Y →
      ∑ w : Fin t, ((stepAux (stop w) (oracle w X Y))^[d] []).length ≤ t * b)
    (hgood_err : ∀ X Y : Finset (Fin m),
      48 * (Finset.univ.filter (fun ω : Ω =>
        ¬ ∀ i : Fin (48 * b), i.1 < d →
          let h := (stepAux (stop (proj ω)) (oracle (proj ω) X Y))^[i.1] []
          (stop (proj ω) h).isSome = false →
          bob ω h Y (alice ω h X) = oracle (proj ω) X Y h)).card ≤ Fintype.card Ω)
    (hcard : Fintype.card (Fin (48 * b) → M × Bool) ≤ 2 ^ K) :
    m ≤ 256 * K := by
  have hfiber_card : ∀ (q : Fin t → Prop) [DecidablePred q],
      (Finset.univ.filter (fun ω : Ω => q (proj ω))).card =
      (Finset.univ.filter q).card * Rcard := by
    intro q _
    rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t := Finset.univ.filter q)
      (fun ω hω => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩)]
    have hcongr : ∀ w ∈ Finset.univ.filter q,
        ((Finset.univ.filter (fun ω : Ω => q (proj ω))).filter (fun ω => proj ω = w)).card = Rcard := by
      intro w hw
      have hqw : q w := (Finset.mem_filter.mp hw).2
      have hset : (Finset.univ.filter (fun ω : Ω => q (proj ω))).filter (fun ω => proj ω = w) =
          Finset.univ.filter (fun ω : Ω => proj ω = w) := by
        ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hqw, h⟩⟩
      rw [hset, hproj_fib w]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  have hΩ_card : Fintype.card Ω = t * Rcard := by
    have h1 := hfiber_card (fun _ => True)
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  set B := 48 * b
  let m₀ : M := Classical.arbitrary M
  let prot : Ω → Finset (Fin m) → Finset (Fin m) → (Fin B → M × Bool) :=
    simProt B d m₀ proj stop alice bob
  let out : Ω → (Fin B → M × Bool) → Bool := fun ω τ =>
    (stop (proj ω) (recHist B d proj stop ω τ B)).getD true
  have hrect : ∀ ω X Y X' Y', prot ω X Y = prot ω X' Y' → prot ω X Y' = prot ω X Y :=
    simProt_rect B d m₀ proj stop alice bob
  have herr0_sim : ∀ X Y : Finset (Fin m), Disjoint X Y →
      8 * (Finset.univ.filter (fun ω : Ω => out ω (prot ω X Y) = true)).card ≤ 3 * Fintype.card Ω := by
    intro X Y hdisj
    set Eprot := Finset.univ.filter (fun ω : Ω =>
      stop (proj ω) ((stepAux (stop (proj ω)) (oracle (proj ω) X Y))^[d] []) ≠ some false)
    set Etime := Finset.univ.filter (fun ω : Ω =>
      48 * b < ((stepAux (stop (proj ω)) (oracle (proj ω) X Y))^[d] []).length)
    set Esim := Finset.univ.filter (fun ω : Ω =>
      ¬ ∀ i : Fin B, i.1 < d →
        let h := (stepAux (stop (proj ω)) (oracle (proj ω) X Y))^[i.1] []
        (stop (proj ω) h).isSome = false →
        bob ω h Y (alice ω h X) = oracle (proj ω) X Y h)
    have hEprot : 3 * Eprot.card ≤ Fintype.card Ω := by
      set Wok := Finset.univ.filter (fun w : Fin t =>
        stop w ((stepAux (stop w) (oracle w X Y))^[d] []) = some false)
      set Wbad := Finset.univ.filter (fun w : Fin t =>
        stop w ((stepAux (stop w) (oracle w X Y))^[d] []) ≠ some false)
      have hEp_eq : Eprot.card = Wbad.card * Rcard :=
        hfiber_card (fun w => stop w ((stepAux (stop w) (oracle w X Y))^[d] []) ≠ some false)
      rw [hEp_eq, hΩ_card]
      have hWsum : Wok.card + Wbad.card = t := by
        have hu : Wok ∪ Wbad = Finset.univ := by
          ext w; simp only [Wok, Wbad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact em _
        have hd : Disjoint Wok Wbad := by
          rw [Finset.disjoint_filter]; intro w _ h1 h2; exact h2 h1
        rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
      have hWbad_le : 3 * Wbad.card ≤ t := by
        have hok := herr0 X Y hdisj
        change 2 * t ≤ 3 * Wok.card at hok
        omega
      calc 3 * (Wbad.card * Rcard) = (3 * Wbad.card) * Rcard := by ring
        _ ≤ t * Rcard := Nat.mul_le_mul_right Rcard hWbad_le
    have hEtime : 48 * Etime.card ≤ Fintype.card Ω := by
      have hEt_eq : Etime.card = (Finset.univ.filter (fun w : Fin t =>
          48 * b < ((stepAux (stop w) (oracle w X Y))^[d] []).length)).card * Rcard :=
        hfiber_card (fun w => 48 * b < ((stepAux (stop w) (oracle w X Y))^[d] []).length)
      rw [hEt_eq, hΩ_card]
      have hm := markov_48 (fun w : Fin t => ((stepAux (stop w) (oracle w X Y))^[d] []).length)
        (hcost X Y hdisj)
      calc 48 * ((Finset.univ.filter (fun w : Fin t =>
            48 * b < ((stepAux (stop w) (oracle w X Y))^[d] []).length)).card * Rcard)
          = (48 * (Finset.univ.filter (fun w : Fin t =>
            48 * b < ((stepAux (stop w) (oracle w X Y))^[d] []).length)).card) * Rcard := by ring
        _ ≤ t * Rcard := Nat.mul_le_mul_right Rcard hm
    have hEsim : 48 * Esim.card ≤ Fintype.card Ω := hgood_err X Y
    have hsub : Finset.univ.filter (fun ω : Ω => out ω (prot ω X Y) = true) ⊆ (Eprot ∪ Etime) ∪ Esim := by
      intro ω hω
      have hout : out ω (prot ω X Y) = true := (Finset.mem_filter.mp hω).2
      by_contra hnot
      simp only [Finset.mem_union, not_or] at hnot
      rcases hnot with ⟨⟨hnotP, hnotT⟩, hnotS⟩
      have hP : stop (proj ω) ((stepAux (stop (proj ω)) (oracle (proj ω) X Y))^[d] []) = some false := by
        simp only [Eprot, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotP
        exact hnotP
      have hT : ((stepAux (stop (proj ω)) (oracle (proj ω) X Y))^[d] []).length ≤ B := by
        simp only [Etime, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotT
        exact hnotT
      have hS : ∀ i : Fin B, i.1 < d →
          let h := (stepAux (stop (proj ω)) (oracle (proj ω) X Y))^[i.1] []
          (stop (proj ω) h).isSome = false →
          bob ω h Y (alice ω h X) = oracle (proj ω) X Y h := by
        simp only [Esim, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotS
        exact hnotS
      have hrec : recHist B d proj stop ω (prot ω X Y) B =
          (stepAux (stop (proj ω)) (oracle (proj ω) X Y))^[d] [] := by
        rw [recHist_simProt B d m₀ proj stop alice bob ω X Y B (le_refl B),
          simHist_eq_true_of_good B d proj stop oracle alice bob ω X Y hS B (le_refl B),
          trueHist_eq_run_of_len_le (stop (proj ω)) (oracle (proj ω) X Y) B d hT]
      simp only [out, hrec, hP, Option.getD_some, Bool.false_eq_true] at hout
    have hcard_le : (Finset.univ.filter (fun ω : Ω => out ω (prot ω X Y) = true)).card ≤
        Eprot.card + Etime.card + Esim.card := by
      calc (Finset.univ.filter (fun ω : Ω => out ω (prot ω X Y) = true)).card
          ≤ ((Eprot ∪ Etime) ∪ Esim).card := Finset.card_le_card hsub
        _ ≤ (Eprot ∪ Etime).card + Esim.card := Finset.card_union_le _ _
        _ ≤ Eprot.card + Etime.card + Esim.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    omega
  have herr1_sim : ∀ X Y : Finset (Fin m), ¬ Disjoint X Y →
      8 * (Finset.univ.filter (fun ω : Ω => out ω (prot ω X Y) = false)).card ≤ 3 * Fintype.card Ω := by
    intro X Y hndisj
    set Eprot := Finset.univ.filter (fun ω : Ω =>
      stop (proj ω) ((stepAux (stop (proj ω)) (oracle (proj ω) X Y))^[d] []) ≠ some true)
    set Esim := Finset.univ.filter (fun ω : Ω =>
      ¬ ∀ i : Fin B, i.1 < d →
        let h := (stepAux (stop (proj ω)) (oracle (proj ω) X Y))^[i.1] []
        (stop (proj ω) h).isSome = false →
        bob ω h Y (alice ω h X) = oracle (proj ω) X Y h)
    have hEprot : 3 * Eprot.card ≤ Fintype.card Ω := by
      set Wok := Finset.univ.filter (fun w : Fin t =>
        stop w ((stepAux (stop w) (oracle w X Y))^[d] []) = some true)
      set Wbad := Finset.univ.filter (fun w : Fin t =>
        stop w ((stepAux (stop w) (oracle w X Y))^[d] []) ≠ some true)
      have hEp_eq : Eprot.card = Wbad.card * Rcard :=
        hfiber_card (fun w => stop w ((stepAux (stop w) (oracle w X Y))^[d] []) ≠ some true)
      rw [hEp_eq, hΩ_card]
      have hWsum : Wok.card + Wbad.card = t := by
        have hu : Wok ∪ Wbad = Finset.univ := by
          ext w; simp only [Wok, Wbad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact em _
        have hd : Disjoint Wok Wbad := by
          rw [Finset.disjoint_filter]; intro w _ h1 h2; exact h2 h1
        rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
      have hWbad_le : 3 * Wbad.card ≤ t := by
        have hok := herr1 X Y hndisj
        change 2 * t ≤ 3 * Wok.card at hok
        omega
      calc 3 * (Wbad.card * Rcard) = (3 * Wbad.card) * Rcard := by ring
        _ ≤ t * Rcard := Nat.mul_le_mul_right Rcard hWbad_le
    have hEsim : 48 * Esim.card ≤ Fintype.card Ω := hgood_err X Y
    have hsub : Finset.univ.filter (fun ω : Ω => out ω (prot ω X Y) = false) ⊆ Eprot ∪ Esim := by
      intro ω hω
      have hout : out ω (prot ω X Y) = false := (Finset.mem_filter.mp hω).2
      by_contra hnot
      simp only [Finset.mem_union, not_or] at hnot
      rcases hnot with ⟨hnotP, hnotS⟩
      have hP : stop (proj ω) ((stepAux (stop (proj ω)) (oracle (proj ω) X Y))^[d] []) = some true := by
        simp only [Eprot, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotP
        exact hnotP
      have hS : ∀ i : Fin B, i.1 < d →
          let h := (stepAux (stop (proj ω)) (oracle (proj ω) X Y))^[i.1] []
          (stop (proj ω) h).isSome = false →
          bob ω h Y (alice ω h X) = oracle (proj ω) X Y h := by
        simp only [Esim, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotS
        exact hnotS
      have hrec : recHist B d proj stop ω (prot ω X Y) B =
          (stepAux (stop (proj ω)) (oracle (proj ω) X Y))^[min B d] [] := by
        rw [recHist_simProt B d m₀ proj stop alice bob ω X Y B (le_refl B),
          simHist_eq_true_of_good B d proj stop oracle alice bob ω X Y hS B (le_refl B)]
      simp only [out, hrec] at hout
      cases hst : stop (proj ω) ((stepAux (stop (proj ω)) (oracle (proj ω) X Y))^[min B d] []) with
      | none =>
          rw [hst] at hout; simp at hout
      | some val =>
          rw [hst] at hout
          simp only [Option.getD_some] at hout
          subst hout
          have his : (stop (proj ω) ((stepAux (stop (proj ω)) (oracle (proj ω) X Y))^[min B d] [])).isSome = true := by
            rw [hst]; rfl
          have heq_run := trueHist_eq_run_of_stopped (stop (proj ω)) (oracle (proj ω) X Y) B d his
          rw [heq_run] at hst
          rw [hP] at hst
          cases hst
    have hcard_le : (Finset.univ.filter (fun ω : Ω => out ω (prot ω X Y) = false)).card ≤
        Eprot.card + Esim.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  exact disj_protocol_lower prot out hrect herr0_sim herr1_sim hcard

lemma main_bound (n m b d t : ℕ) (ht : 0 < t)
    (A C J : Finset (Fin n)) (hCJ : Disjoint C J)
    (hCA : C.card ≤ A.card) (hACS : A.card ≤ C.card + (Finset.univ \ (C ∪ J)).card)
    (P Q : Fin m → Fin n × Fin n) (F : Finset (Fin n × Fin n))
    (hPsub : Finset.univ.image P ⊆ A.product (C ∪ (Finset.univ \ (C ∪ J))))
    (hQsub : Finset.univ.image Q ⊆ (Finset.univ \ A).product (J ∪ (Finset.univ \ (C ∪ J))))
    (hFsub : F ⊆ A.product (C ∪ (Finset.univ \ (C ∪ J))) ∪
      (Finset.univ \ A).product (J ∪ (Finset.univ \ (C ∪ J))))
    (ask : Fin t → List Bool → Finset (Fin n × Fin n))
    (stop : Fin t → List Bool → Option Bool)
    (oracle : Fin t → Finset (Fin m) → Finset (Fin m) → List Bool → Bool)
    (horacle : ∀ w X Y h, oracle w X Y h = true ↔
      ∃ a : Equiv.Perm (Fin n), ∀ i, (i, a i) ∈ (F ∪ (X.image P ∪ Y.image Q)) ∩ ask w h)
    (hstop : ∀ X Y w, (stop w ((stepAux (stop w) (oracle w X Y))^[d] [])).isSome = true)
    (herr0 : ∀ X Y, Disjoint X Y →
      2 * t ≤ 3 * (Finset.univ.filter (fun w : Fin t =>
        stop w ((stepAux (stop w) (oracle w X Y))^[d] []) = some false)).card)
    (herr1 : ∀ X Y, ¬ Disjoint X Y →
      2 * t ≤ 3 * (Finset.univ.filter (fun w : Fin t =>
        stop w ((stepAux (stop w) (oracle w X Y))^[d] []) = some true)).card)
    (hcost : ∀ X Y, Disjoint X Y →
      ∑ w : Fin t, ((stepAux (stop w) (oracle w X Y))^[d] []).length ≤ t * b) :
    let S := Finset.univ \ (C ∪ J)
    let k := A.card - C.card
    let z := S.card.choose k
    m ≤ 200000 * (1 + b * (1 + min z (Nat.clog 2 z +
      k * (S.card - k) * Nat.clog 2 (2 + n * (b + 1))))) := by
  intro S k z
  by_cases hm : m = 0
  · subst hm; exact Nat.zero_le _
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  by_cases hn : n = 0
  · subst hn; exact (P ⟨0, hm_pos⟩).1.elim0
  by_cases hb : b = 0
  · exfalso
    have hcost0 := hcost ∅ ∅ (Finset.disjoint_empty_left ∅)
    rw [hb, mul_zero] at hcost0
    have hlen0 : ∀ w : Fin t, ((stepAux (stop w) (oracle w ∅ ∅))^[d] []).length = 0 := by
      intro w
      have hle : ((stepAux (stop w) (oracle w ∅ ∅))^[d] []).length ≤
          ∑ u : Fin t, ((stepAux (stop u) (oracle u ∅ ∅))^[d] []).length :=
        Finset.single_le_sum (f := fun u : Fin t => ((stepAux (stop u) (oracle u ∅ ∅))^[d] []).length)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
      omega
    have hstop_nil : ∀ w : Fin t, (stop w []).isSome = true := by
      intro w
      have hnil : (stepAux (stop w) (oracle w ∅ ∅))^[d] [] = [] :=
        List.eq_nil_of_length_eq_zero (hlen0 w)
      have hs := hstop ∅ ∅ w
      rw [hnil] at hs
      exact hs
    have hrun_nil : ∀ w X Y, (stepAux (stop w) (oracle w X Y))^[d] [] = [] := by
      intro w X Y
      simpa using iterate_stepAux_of_isSome (stop w) (oracle w X Y) 0 (hstop_nil w) d
    let x₀ : Fin m := ⟨0, hm_pos⟩
    have herr_empty := herr0 ∅ ∅ (Finset.disjoint_empty_left ∅)
    have hnd : ¬ Disjoint ({x₀} : Finset (Fin m)) {x₀} := by
      intro hd
      exact Finset.disjoint_left.mp hd (Finset.mem_singleton_self x₀) (Finset.mem_singleton_self x₀)
    have herr_sing := herr1 {x₀} {x₀} hnd
    simp only [hrun_nil] at herr_empty herr_sing
    set Sfalse := Finset.univ.filter (fun w : Fin t => stop w [] = some false)
    set Strue := Finset.univ.filter (fun w : Fin t => stop w [] = some true)
    have hdisj_ft : Disjoint Sfalse Strue := by
      rw [Finset.disjoint_filter]
      intro w _ hf ht'
      rw [hf] at ht'
      cases ht'
    have hsum_le : Sfalse.card + Strue.card ≤ t := by
      rw [← Finset.card_union_of_disjoint hdisj_ft]
      simpa [Fintype.card_fin] using Finset.card_le_univ (Sfalse ∪ Strue)
    omega
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  let left : Finset (Fin n × Fin n) := A.product (C ∪ S)
  let right : Finset (Fin n × Fin n) := (Finset.univ \ A).product (J ∪ S)
  let HA : Fin t → List Bool → Finset (Fin m) → Finset (Fin n × Fin n) := fun w h X =>
    ((F ∩ left) ∪ X.image P) ∩ ask w h
  let HB : Fin t → List Bool → Finset (Fin m) → Finset (Fin n × Fin n) := fun w h Y =>
    ((F ∩ right) ∪ Y.image Q) ∩ ask w h
  have hHA_sub : ∀ w h X, HA w h X ⊆ left := by
    intro w h X e he
    have he1 := (Finset.mem_inter.mp he).1
    rcases Finset.mem_union.mp he1 with hFL | hXP
    · exact (Finset.mem_inter.mp hFL).2
    · rcases Finset.mem_image.mp hXP with ⟨x, _, rfl⟩
      exact hPsub (Finset.mem_image_of_mem P (Finset.mem_univ x))
  have hHB_sub : ∀ w h Y, HB w h Y ⊆ right := by
    intro w h Y e he
    have he1 := (Finset.mem_inter.mp he).1
    rcases Finset.mem_union.mp he1 with hFR | hYQ
    · exact (Finset.mem_inter.mp hFR).2
    · rcases Finset.mem_image.mp hYQ with ⟨y, _, rfl⟩
      exact hQsub (Finset.mem_image_of_mem Q (Finset.mem_univ y))
  have hHAB_eq : ∀ w h X Y, HA w h X ∪ HB w h Y = (F ∪ (X.image P ∪ Y.image Q)) ∩ ask w h := by
    intro w h X Y
    ext e
    simp only [HA, HB, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨h1 | h2, ha⟩ | ⟨h1 | h2, ha⟩)
      · exact ⟨Or.inl h1.1, ha⟩
      · exact ⟨Or.inr (Or.inl h2), ha⟩
      · exact ⟨Or.inl h1.1, ha⟩
      · exact ⟨Or.inr (Or.inr h2), ha⟩
    · rintro ⟨hF | (hXP | hYQ), ha⟩
      · rcases Finset.mem_union.mp (hFsub hF) with hL | hR
        · exact Or.inl ⟨Or.inl ⟨hF, hL⟩, ha⟩
        · exact Or.inr ⟨Or.inl ⟨hF, hR⟩, ha⟩
      · exact Or.inl ⟨Or.inr hXP, ha⟩
      · exact Or.inr ⟨Or.inr hYQ, ha⟩
  have hbound_table : m ≤ 200000 * (1 + b * (1 + z)) := by
    rcases alice_bob_table_equiv A C J hCJ hCA hACS with ⟨aliceT, bobT, hTab⟩
    have : Nonempty (TableMsg S k) := ⟨fun _ => false⟩
    have hfib : ∀ w : Fin t, (Finset.univ.filter (fun ω : Fin t => ω = w)).card = 1 := by
      intro w
      have hset : Finset.univ.filter (fun ω : Fin t => ω = w) = {w} := by
        ext ω; simp
      rw [hset, Finset.card_singleton]
    have hgood : ∀ X Y : Finset (Fin m),
        48 * (Finset.univ.filter (fun w : Fin t =>
          ¬ ∀ i : Fin (48 * b), i.1 < d →
            let h := (stepAux (stop w) (oracle w X Y))^[i.1] []
            (stop w h).isSome = false →
            bobT (HB w h Y) (aliceT (HA w h X)) = oracle w X Y h)).card ≤ Fintype.card (Fin t) := by
      intro X Y
      have hempty : (Finset.univ.filter (fun w : Fin t =>
          ¬ ∀ i : Fin (48 * b), i.1 < d →
            let h := (stepAux (stop w) (oracle w X Y))^[i.1] []
            (stop w h).isSome = false →
            bobT (HB w h Y) (aliceT (HA w h X)) = oracle w X Y h)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _
        rw [not_not]
        intro i _ h _
        have heq := hTab (HA w h X) (HB w h Y) (hHA_sub w h X) (hHB_sub w h Y)
        rw [hHAB_eq w h X Y] at heq
        exact Bool.eq_iff_iff.mpr (heq.trans (horacle w X Y h).symm)
      rw [hempty, mul_zero]; exact Nat.zero_le _
    have hcardT : Fintype.card (Fin (48 * b) → TableMsg S k × Bool) ≤ 2 ^ (48 * b * (1 + z)) := by
      rw [Fintype.card_fun, Fintype.card_prod, card_tableMsg, Fintype.card_bool, Fintype.card_fin]
      have h1 : 2 ^ z * 2 = 2 ^ (1 + z) := by rw [pow_add, pow_one, mul_comm]
      rw [h1, ← pow_mul, mul_comm (1 + z) (48 * b)]
    have hm1 := sim_protocol_lower
      (Rcard := 1) (K := 48 * b * (1 + z))
      (fun w : Fin t => w) hfib stop oracle
      (fun w h X => aliceT (HA w h X)) (fun w h Y msg => bobT (HB w h Y) msg)
      herr0 herr1 hcost hgood hcardT
    have hcalc : 256 * (48 * b * (1 + z)) ≤ 200000 * (1 + b * (1 + z)) := by
      have : 256 * (48 * b * (1 + z)) = 12288 * (b * (1 + z)) := by ring
      omega
    exact hm1.trans hcalc
  have hbound_field : m ≤ 200000 * (1 + b * (1 + (Nat.clog 2 z +
      k * (S.card - k) * Nat.clog 2 (2 + n * (b + 1))))) := by
    let N₀ : ℕ := 2304 * n * (b + 1) + 1
    rcases Nat.exists_prime_lt_and_le_two_mul N₀ (by omega) with ⟨p, hp_prime, hp_lt, hp_le⟩
    have : Fact p.Prime := ⟨hp_prime⟩
    have hp_pos : 0 < p := hp_prime.pos
    have : NeZero p := ⟨Nat.ne_of_gt hp_pos⟩
    rcases alice_bob_field_equiv (p := p) A C J hCJ hCA hACS with ⟨aliceF, bobF, hFld⟩
    let R := Fin n × Fin n → ZMod p
    let Ω := Fin t × R
    have : Nonempty R := ⟨fun _ => 0⟩
    have : Nonempty Ω := ⟨(⟨0, ht⟩, fun _ => 0)⟩
    have : Nonempty (FieldMsg p S k) := ⟨none⟩
    have hRcard : Fintype.card R = p ^ (n * n) := by
      simp [R, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    have hfib : ∀ w : Fin t, (Finset.univ.filter (fun ω : Ω => ω.1 = w)).card = p ^ (n * n) := by
      intro w
      rw [← hRcard, ← Finset.card_univ]
      apply Finset.card_bij (fun ω _ => ω.2)
      · intro _ _; exact Finset.mem_univ _
      · intro ω₁ h₁ ω₂ h₂ heq
        exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
      · intro r _
        exact ⟨(w, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    have hgood : ∀ X Y : Finset (Fin m),
        48 * (Finset.univ.filter (fun ω : Ω =>
          ¬ ∀ i : Fin (48 * b), i.1 < d →
            let h := (stepAux (stop ω.1) (oracle ω.1 X Y))^[i.1] []
            (stop ω.1 h).isSome = false →
            bobF ω.2 (HB ω.1 h Y) (aliceF ω.2 (HA ω.1 h X)) = oracle ω.1 X Y h)).card ≤
          Fintype.card Ω := by
      intro X Y
      set BadAll := Finset.univ.filter (fun ω : Ω =>
        ¬ ∀ i : Fin (48 * b), i.1 < d →
          let h := (stepAux (stop ω.1) (oracle ω.1 X Y))^[i.1] []
          (stop ω.1 h).isSome = false →
          bobF ω.2 (HB ω.1 h Y) (aliceF ω.2 (HA ω.1 h X)) = oracle ω.1 X Y h)
      have hbad_row : ∀ w : Fin t,
          p * (Finset.univ.filter (fun r : R =>
            ¬ ∀ i : Fin (48 * b), i.1 < d →
              let h := (stepAux (stop w) (oracle w X Y))^[i.1] []
              (stop w h).isSome = false →
              bobF r (HB w h Y) (aliceF r (HA w h X)) = oracle w X Y h)).card ≤
          (48 * b) * (n * p ^ (n * n)) := by
        intro w
        let BadStep : Fin (48 * b) → Finset R := fun i =>
          let h := (stepAux (stop w) (oracle w X Y))^[i.1] []
          let H := (F ∪ (X.image P ∪ Y.image Q)) ∩ ask w h
          Finset.univ.filter (fun r : R =>
            (∃ a : Equiv.Perm (Fin n), ∀ u, (u, a u) ∈ H) ∧
            (boardMat H r).det = 0)
        have hsub_bi : Finset.univ.filter (fun r : R =>
            ¬ ∀ i : Fin (48 * b), i.1 < d →
              let h := (stepAux (stop w) (oracle w X Y))^[i.1] []
              (stop w h).isSome = false →
              bobF r (HB w h Y) (aliceF r (HA w h X)) = oracle w X Y h) ⊆
            Finset.univ.biUnion BadStep := by
          intro r hr
          have hnot := (Finset.mem_filter.mp hr).2
          dsimp only at hnot
          push Not at hnot
          rcases hnot with ⟨i, _, _, hne⟩
          rw [Finset.mem_biUnion]
          refine ⟨i, Finset.mem_univ i, ?_⟩
          set h := (stepAux (stop w) (oracle w X Y))^[i.1] []
          set H := (F ∪ (X.image P ∪ Y.image Q)) ∩ ask w h
          have heq := hFld r (HA w h X) (HB w h Y) (hHA_sub w h X) (hHB_sub w h Y)
          rw [hHAB_eq w h X Y] at heq
          dsimp only [BadStep]
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ r, ?_⟩
          by_cases hperm : ∃ a : Equiv.Perm (Fin n), ∀ u, (u, a u) ∈ H
          · refine ⟨hperm, ?_⟩
            have hor : oracle w X Y h = true := (horacle w X Y h).mpr hperm
            have hbf : bobF r (HB w h Y) (aliceF r (HA w h X)) ≠ true := by
              rw [hor] at hne; exact hne
            by_contra hdet
            exact hbf (heq.mpr hdet)
          · exfalso
            have hor : oracle w X Y h = false := by
              cases hval : oracle w X Y h
              · rfl
              · exact (hperm ((horacle w X Y h).mp hval)).elim
            have hdet0 : (boardMat H r).det = 0 := det_eq_zero_of_no_perm H r hperm
            have hbf : bobF r (HB w h Y) (aliceF r (HA w h X)) = false := by
              cases hval : bobF r (HB w h Y) (aliceF r (HA w h X))
              · rfl
              · exact (heq.mp hval hdet0).elim
            exact hne (hbf.trans hor.symm)
        have hstep_le : ∀ i : Fin (48 * b), p * (BadStep i).card ≤ n * p ^ (n * n) := by
          intro i
          set h := (stepAux (stop w) (oracle w X Y))^[i.1] []
          set H := (F ∪ (X.image P ∪ Y.image Q)) ∩ ask w h
          by_cases hperm : ∃ a : Equiv.Perm (Fin n), ∀ u, (u, a u) ∈ H
          · have hset : BadStep i = Finset.univ.filter (fun r : R => (boardMat H r).det = 0) := by
              ext r
              dsimp only [BadStep]
              rw [Finset.mem_filter, Finset.mem_filter]
              exact ⟨fun h1 => ⟨h1.1, h1.2.2⟩, fun h2 => ⟨h2.1, ⟨hperm, h2.2⟩⟩⟩
            rw [hset]
            exact det_zero_card_le n H hperm
          · have hset : BadStep i = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro r hr
              dsimp only [BadStep] at hr
              exact hperm (Finset.mem_filter.mp hr).2.1
            rw [hset, Finset.card_empty, mul_zero]; exact Nat.zero_le _
        calc p * (Finset.univ.filter (fun r : R =>
              ¬ ∀ i : Fin (48 * b), i.1 < d →
                let h := (stepAux (stop w) (oracle w X Y))^[i.1] []
                (stop w h).isSome = false →
                bobF r (HB w h Y) (aliceF r (HA w h X)) = oracle w X Y h)).card
            ≤ p * (Finset.univ.biUnion BadStep).card := Nat.mul_le_mul_left p (Finset.card_le_card hsub_bi)
          _ ≤ p * ∑ i : Fin (48 * b), (BadStep i).card := Nat.mul_le_mul_left p Finset.card_biUnion_le
          _ = ∑ i : Fin (48 * b), p * (BadStep i).card := Finset.mul_sum _ _ _
          _ ≤ ∑ _i : Fin (48 * b), (n * p ^ (n * n)) := Finset.sum_le_sum (fun i _ => hstep_le i)
          _ = (48 * b) * (n * p ^ (n * n)) := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
      have hbad_sum : BadAll.card = ∑ w : Fin t,
          (Finset.univ.filter (fun r : R =>
            ¬ ∀ i : Fin (48 * b), i.1 < d →
              let h := (stepAux (stop w) (oracle w X Y))^[i.1] []
              (stop w h).isSome = false →
              bobF r (HB w h Y) (aliceF r (HA w h X)) = oracle w X Y h)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro w _
        apply Finset.card_bij (fun ω _ => ω.2)
        · intro ω hω
          rcases Finset.mem_filter.mp hω with ⟨hB, hw⟩
          have hnot := (Finset.mem_filter.mp hB).2
          rw [hw] at hnot
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
        · intro ω₁ h₁ ω₂ h₂ heq
          exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
        · intro r hr
          have hnot := (Finset.mem_filter.mp hr).2
          exact ⟨(w, r), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩, rfl⟩, rfl⟩
      have hΩ_eq : Fintype.card Ω = t * p ^ (n * n) := by
        simp [Ω, Fintype.card_prod, Fintype.card_fin, hRcard]
      have hp_bound : p * BadAll.card ≤ (48 * b * n) * Fintype.card Ω := by
        rw [hbad_sum, Finset.mul_sum]
        calc ∑ w : Fin t, p * (Finset.univ.filter (fun r : R =>
              ¬ ∀ i : Fin (48 * b), i.1 < d →
                let h := (stepAux (stop w) (oracle w X Y))^[i.1] []
                (stop w h).isSome = false →
                bobF r (HB w h Y) (aliceF r (HA w h X)) = oracle w X Y h)).card
            ≤ ∑ _w : Fin t, ((48 * b) * (n * p ^ (n * n))) := Finset.sum_le_sum (fun w _ => hbad_row w)
          _ = t * ((48 * b) * (n * p ^ (n * n))) := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
          _ = (48 * b * n) * (t * p ^ (n * n)) := by ring
          _ = (48 * b * n) * Fintype.card Ω := by rw [hΩ_eq]
      have h48_le_p : 48 * (48 * b * n) ≤ p := by
        have h1 : 48 * (48 * b * n) = 2304 * n * b := by ring
        have h2 : 2304 * n * b ≤ 2304 * n * (b + 1) := Nat.mul_le_mul_left _ (Nat.le_succ b)
        omega
      have hmul_le : p * (48 * BadAll.card) ≤ p * Fintype.card Ω := by
        calc p * (48 * BadAll.card) = 48 * (p * BadAll.card) := by ring
          _ ≤ 48 * ((48 * b * n) * Fintype.card Ω) := Nat.mul_le_mul_left 48 hp_bound
          _ = (48 * (48 * b * n)) * Fintype.card Ω := by ring
          _ ≤ p * Fintype.card Ω := Nat.mul_le_mul_right _ h48_le_p
      exact Nat.le_of_mul_le_mul_left hmul_le hp_pos
    have hk_le : k ≤ S.card := by
      have hACS_S : A.card ≤ C.card + S.card := hACS
      omega
    have hz_pos : 1 ≤ z := Nat.choose_pos hk_le
    have hcardF : Fintype.card (Fin (48 * b) → FieldMsg p S k × Bool) ≤
        2 ^ (672 * b * (1 + Nat.clog 2 z + k * (S.card - k) * Nat.clog 2 (2 + n * (b + 1)))) := by
      rw [Fintype.card_fun, Fintype.card_prod, card_fieldMsg, Fintype.card_bool, Fintype.card_fin]
      exact field_card_pow_bound n b z (k * (S.card - k)) p hz_pos hp_pos hp_le
    have hm2 := sim_protocol_lower
      (Rcard := p ^ (n * n))
      (K := 672 * b * (1 + Nat.clog 2 z + k * (S.card - k) * Nat.clog 2 (2 + n * (b + 1))))
      Prod.fst hfib stop oracle
      (fun ω h X => aliceF ω.2 (HA ω.1 h X)) (fun ω h Y msg => bobF ω.2 (HB ω.1 h Y) msg)
      herr0 herr1 hcost hgood hcardF
    have hcalc : 256 * (672 * b * (1 + Nat.clog 2 z + k * (S.card - k) * Nat.clog 2 (2 + n * (b + 1)))) ≤
        200000 * (1 + b * (1 + (Nat.clog 2 z + k * (S.card - k) * Nat.clog 2 (2 + n * (b + 1))))) := by
      set E := Nat.clog 2 z + k * (S.card - k) * Nat.clog 2 (2 + n * (b + 1))
      have h1 : 256 * (672 * b * (1 + Nat.clog 2 z + k * (S.card - k) * Nat.clog 2 (2 + n * (b + 1)))) =
          172032 * (b * (1 + E)) := by
        simp only [E]; ring
      have h2 : 200000 * (1 + b * (1 + (Nat.clog 2 z + k * (S.card - k) * Nat.clog 2 (2 + n * (b + 1))))) =
          200000 + 200000 * (b * (1 + E)) := by
        simp only [E]; ring
      omega
    exact hm2.trans hcalc
  rcases le_total z (Nat.clog 2 z + k * (S.card - k) * Nat.clog 2 (2 + n * (b + 1))) with hle | hle
  · rw [min_eq_left hle]; exact hbound_table
  · rw [min_eq_right hle]; exact hbound_field

lemma mem_sdiff_any {α : Type*} {d : DecidableEq α} {s t : Finset α} {a : α} :
    a ∈ (letI := d; s \ t) ↔ a ∈ s ∧ a ∉ t :=
  letI := d; Finset.mem_sdiff

lemma mem_union_any {α : Type*} {d : DecidableEq α} {s t : Finset α} {a : α} :
    a ∈ (letI := d; s ∪ t) ↔ a ∈ s ∨ a ∈ t :=
  letI := d; Finset.mem_union

lemma mem_inter_any {α : Type*} {d : DecidableEq α} {s t : Finset α} {a : α} :
    a ∈ (letI := d; s ∩ t) ↔ a ∈ s ∧ a ∈ t :=
  letI := d; Finset.mem_inter

lemma mem_image_any {α β : Type*} {d : DecidableEq β} {f : α → β} {s : Finset α} {b : β} :
    b ∈ (letI := d; s.image f) ↔ ∃ a ∈ s, f a = b :=
  letI := d; Finset.mem_image

lemma mem_filter_any {α : Type*} {p : α → Prop} {d : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ (letI := d; s.filter p) ↔ a ∈ s ∧ p a :=
  letI := d; Finset.mem_filter

lemma mem_product_any {α β : Type*} {s : Finset α} {t : Finset β} {p : α × β} :
    p ∈ s.product t ↔ p.1 ∈ s ∧ p.2 ∈ t :=
  Finset.mem_product

lemma decide_true_any {p : Prop} {d : Decidable p} :
    (@decide p d = true) ↔ p :=
  by rw [@decide_eq_true_eq p d]

lemma decide_false_any {p : Prop} {d : Decidable p} :
    (@decide p d = false) ↔ ¬ p :=
  @decide_eq_false_iff_not p d

end PEqualNP.Outside.L_pcx_569_aux

theorem PEqualNP.Outside.L_pcx_569 :
  (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∃ c : Nat, 0 < c ∧ ∀ (n m b d t : Nat), 0 < t →
    ∀ A C J : Finset (Fin n), Disjoint C J →
      let S := Finset.univ \ (C ∪ J)
      let k := A.card - C.card
      let z := S.card.choose k
      let left := A.product (C ∪ S)
      let right := (Finset.univ \ A).product (J ∪ S)
      C.card ≤ A.card → A.card ≤ C.card + S.card →
      ∀ (P Q : Fin m → Fin n × Fin n) (F : Finset (Fin n × Fin n)),
        Function.Injective P → Function.Injective Q →
        Finset.univ.image P ⊆ left → Finset.univ.image Q ⊆ right →
        F ⊆ left ∪ right → Disjoint F (Finset.univ.image P ∪ Finset.univ.image Q) →
        ∀ (ask : Fin t → List Bool → Finset (Fin n × Fin n))
          (stop : Fin t → List Bool → Option Bool),
          let run := fun (w : Fin t) (X Y : Finset (Fin m)) =>
            let board := F ∪ (X.image P ∪ Y.image Q)
            (List.range d).foldl (fun (h : List Bool) _ =>
              if (stop w h).isSome then h else
                h ++ [decide (∃ a : Equiv.Perm (Fin n),
                  ∀ i, (i, a i) ∈ board ∩ ask w h)]) []
          (∀ X Y w, (stop w (run w X Y)).isSome) →
          (∀ X Y, 2*t ≤ 3*(Finset.univ.filter (fun w : Fin t =>
            stop w (run w X Y) = some (decide (¬ Disjoint X Y)))).card) →
          (∀ X Y, Disjoint X Y → (∑ w : Fin t, (run w X Y).length) ≤ t*b) →
          m ≤ c * (1 + b * (1 + min z (Nat.clog 2 z +
            k * (S.card-k) * Nat.clog 2 (2 + n*(b+1)))))) := by
  refine ⟨200000, by norm_num, ?_⟩
  intro n m b d t ht A C J hCJ S k z left right hCA hACS P Q F _hPinj _hQinj hPsub hQsub hFsub _hFdisj
    ask stop run hstop herr hcost
  let S' : Finset (Fin n) := Finset.univ \ (C ∪ J)
  have hSeq : S = S' := by
    ext x
    dsimp only [S, S']
    rw [PEqualNP.Outside.L_pcx_569_aux.mem_sdiff_any, PEqualNP.Outside.L_pcx_569_aux.mem_sdiff_any,
      PEqualNP.Outside.L_pcx_569_aux.mem_union_any, PEqualNP.Outside.L_pcx_569_aux.mem_union_any]
  have hLeftEq : left = A.product (C ∪ S') := by
    ext ⟨i, j⟩
    dsimp only [left]
    rw [PEqualNP.Outside.L_pcx_569_aux.mem_product_any, PEqualNP.Outside.L_pcx_569_aux.mem_product_any,
      PEqualNP.Outside.L_pcx_569_aux.mem_union_any, PEqualNP.Outside.L_pcx_569_aux.mem_union_any, hSeq]
  have hRightEq : right = (Finset.univ \ A).product (J ∪ S') := by
    ext ⟨i, j⟩
    dsimp only [right]
    rw [PEqualNP.Outside.L_pcx_569_aux.mem_product_any, PEqualNP.Outside.L_pcx_569_aux.mem_product_any,
      PEqualNP.Outside.L_pcx_569_aux.mem_sdiff_any, PEqualNP.Outside.L_pcx_569_aux.mem_sdiff_any,
      PEqualNP.Outside.L_pcx_569_aux.mem_union_any, PEqualNP.Outside.L_pcx_569_aux.mem_union_any, hSeq]
  have hACS' : A.card ≤ C.card + S'.card := hSeq ▸ hACS
  have hPsub' : Finset.univ.image P ⊆ A.product (C ∪ S') := by
    intro e he
    rw [← hLeftEq]
    apply hPsub
    rw [PEqualNP.Outside.L_pcx_569_aux.mem_image_any] at he ⊢
    exact he
  have hQsub' : Finset.univ.image Q ⊆ (Finset.univ \ A).product (J ∪ S') := by
    intro e he
    rw [← hRightEq]
    apply hQsub
    rw [PEqualNP.Outside.L_pcx_569_aux.mem_image_any] at he ⊢
    exact he
  have hFsub' : F ⊆ A.product (C ∪ S') ∪ (Finset.univ \ A).product (J ∪ S') := by
    intro e he
    have hm := hFsub he
    rw [PEqualNP.Outside.L_pcx_569_aux.mem_union_any] at hm ⊢
    rw [← hLeftEq, ← hRightEq]
    exact hm
  let oracle : Fin t → Finset (Fin m) → Finset (Fin m) → List Bool → Bool := fun w X Y h =>
    decide (∃ a : Equiv.Perm (Fin n), ∀ i, (i, a i) ∈ (F ∪ (X.image P ∪ Y.image Q)) ∩ ask w h)
  have horacle : ∀ w X Y h, oracle w X Y h = true ↔
      ∃ a : Equiv.Perm (Fin n), ∀ i, (i, a i) ∈ (F ∪ (X.image P ∪ Y.image Q)) ∩ ask w h := by
    intro w X Y h
    dsimp only [oracle]
    rw [PEqualNP.Outside.L_pcx_569_aux.decide_true_any]
  have hrun_eq : ∀ w X Y, run w X Y =
      (PEqualNP.Outside.L_pcx_569_aux.stepAux (stop w) (oracle w X Y))^[d] [] := by
    intro w X Y
    dsimp only [run]
    rw [PEqualNP.Outside.L_pcx_569_aux.foldl_range_const]
    congr 1
    funext h
    unfold PEqualNP.Outside.L_pcx_569_aux.stepAux
    cases (stop w h).isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1; congr 1
      apply Bool.eq_iff_iff.mpr
      rw [PEqualNP.Outside.L_pcx_569_aux.decide_true_any, horacle w X Y h]
      refine exists_congr (fun a => forall_congr' (fun i => ?_))
      rw [PEqualNP.Outside.L_pcx_569_aux.mem_inter_any, PEqualNP.Outside.L_pcx_569_aux.mem_inter_any,
        PEqualNP.Outside.L_pcx_569_aux.mem_union_any, PEqualNP.Outside.L_pcx_569_aux.mem_union_any,
        PEqualNP.Outside.L_pcx_569_aux.mem_union_any, PEqualNP.Outside.L_pcx_569_aux.mem_union_any,
        PEqualNP.Outside.L_pcx_569_aux.mem_image_any, PEqualNP.Outside.L_pcx_569_aux.mem_image_any,
        PEqualNP.Outside.L_pcx_569_aux.mem_image_any, PEqualNP.Outside.L_pcx_569_aux.mem_image_any]
    · simp only [↓reduceIte]
  have hstop' : ∀ X Y w,
      (stop w ((PEqualNP.Outside.L_pcx_569_aux.stepAux (stop w) (oracle w X Y))^[d] [])).isSome = true := by
    intro X Y w; rw [← hrun_eq w X Y]; exact hstop X Y w
  have herr0' : ∀ X Y, Disjoint X Y →
      2 * t ≤ 3 * (Finset.univ.filter (fun w : Fin t =>
        stop w ((PEqualNP.Outside.L_pcx_569_aux.stepAux (stop w) (oracle w X Y))^[d] []) = some false)).card := by
    intro X Y hdisj
    have h := herr X Y
    refine h.trans (Nat.mul_le_mul_left 3 (le_of_eq (congr_arg Finset.card ?_)))
    ext w
    rw [PEqualNP.Outside.L_pcx_569_aux.mem_filter_any, PEqualNP.Outside.L_pcx_569_aux.mem_filter_any,
      hrun_eq w X Y]
    have hdec : @decide (¬ Disjoint X Y) (Classical.propDecidable _) = false := by
      rw [PEqualNP.Outside.L_pcx_569_aux.decide_false_any]; exact not_not.mpr hdisj
    rw [hdec]
  have herr1' : ∀ X Y, ¬ Disjoint X Y →
      2 * t ≤ 3 * (Finset.univ.filter (fun w : Fin t =>
        stop w ((PEqualNP.Outside.L_pcx_569_aux.stepAux (stop w) (oracle w X Y))^[d] []) = some true)).card := by
    intro X Y hndisj
    have h := herr X Y
    refine h.trans (Nat.mul_le_mul_left 3 (le_of_eq (congr_arg Finset.card ?_)))
    ext w
    rw [PEqualNP.Outside.L_pcx_569_aux.mem_filter_any, PEqualNP.Outside.L_pcx_569_aux.mem_filter_any,
      hrun_eq w X Y]
    have hdec : @decide (¬ Disjoint X Y) (Classical.propDecidable _) = true := by
      rw [PEqualNP.Outside.L_pcx_569_aux.decide_true_any]; exact hndisj
    rw [hdec]
  have hcost' : ∀ X Y, Disjoint X Y →
      ∑ w : Fin t, ((PEqualNP.Outside.L_pcx_569_aux.stepAux (stop w) (oracle w X Y))^[d] []).length ≤ t * b := by
    intro X Y hdisj
    simpa only [← hrun_eq] using hcost X Y hdisj
  have hres := PEqualNP.Outside.L_pcx_569_aux.main_bound n m b d t ht A C J hCJ hCA hACS'
    P Q F hPsub' hQsub' hFsub' ask stop oracle horacle hstop' herr0' herr1' hcost'
  simpa only [S, k, z, hSeq] using hres
