import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

theorem PEqualNP.Outside.L_lib_2584 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ p r : Nat, 2 ≤ p →
  ∀ (K : Fin p → Fin p → ℝ) (A : Fin r → Fin p → ℝ),
  (∀ i j, 0 ≤ K i j) → (∀ i, (∑ j, K i j) = 1) → (∀ j, (∑ i, K i j) = 1) →
  (∀ b, (∑ j, |A b j|) ≤ 1) →
  let base := fun (x : Fin p → ℝ) (i : Fin p) => ∑ j, K i j * x j
  ∀ γ : ℝ, 0 < γ → (∀ x, (∑ j, x j) = 0 → γ * ‖x‖ ≤ ‖base x‖) →
    ∃ i : Fin p, ∃ x : Fin p → ℝ, (∑ j, x j) = 0 ∧ ‖x‖ = 1 ∧
      (∀ j, j ≠ i → (((p : ℝ)-1)*γ)* |base x j| ≤ max γ (2*(r : ℝ))) ∧
      (∀ b, (((p : ℝ)-1)*γ) * |∑ j, A b j * x j| ≤ max γ (2*(r : ℝ)))) := by
  dsimp only
  intro p r hp K A hK_nonneg hK_row hK_col hA γ hγ hcoerc
  let base : (Fin p → ℝ) → Fin p → ℝ := fun x i => ∑ j, K i j * x j
  change ∀ x, (∑ j, x j) = 0 → γ * ‖x‖ ≤ ‖base x‖ at hcoerc
  have hp_pos_nat : 0 < p := Nat.lt_of_lt_of_le Nat.zero_lt_two hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos_nat
  have hp_sub : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have : Nonempty (Fin p) := ⟨⟨0, hp_pos_nat⟩⟩
  let H : Submodule ℝ (Fin p → ℝ) :=
    { carrier := {x | (∑ j, x j) = 0}, zero_mem' := by simp, add_mem' := by
        intro x y hx hy
        show (∑ j, (x + y) j) = 0
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        rw [show (∑ j, x j) = 0 from hx, show (∑ j, y j) = 0 from hy, add_zero]
      smul_mem' := by
        intro c x hx
        show (∑ j, (c • x) j) = 0
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [show (∑ j, x j) = 0 from hx, mul_zero] }
  have hbase_sum : ∀ x : Fin p → ℝ, (∑ i, base x i) = ∑ j, x j := by
    intro x
    change (∑ i, ∑ j, K i j * x j) = ∑ j, x j
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hK_col j, one_mul]
  have hbase_norm : ∀ x : Fin p → ℝ, ‖base x‖ ≤ ‖x‖ := by
    intro x
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    intro i
    rw [Real.norm_eq_abs]
    calc
      |base x i| = |∑ j, K i j * x j| := rfl
      _ ≤ ∑ j, |K i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, K i j * |x j| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (hK_nonneg i j)]
      _ ≤ ∑ j, K i j * ‖x‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j) (hK_nonneg i j)
      _ = (∑ j, K i j) * ‖x‖ := by rw [Finset.sum_mul]
      _ = ‖x‖ := by rw [hK_row i, one_mul]
  let baseLin : H →ₗ[ℝ] H :=
    { toFun := fun x => ⟨base x.1, by
        show (∑ i, base x.1 i) = 0
        rw [hbase_sum x.1, x.2]⟩
      map_add' := by
        intro x y
        ext i
        change (∑ j, K i j * (x.1 j + y.1 j)) = (∑ j, K i j * x.1 j) + (∑ j, K i j * y.1 j)
        simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext i
        change (∑ j, K i j * (c * x.1 j)) = c * (∑ j, K i j * x.1 j)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  have hbaseLin_inj : Function.Injective baseLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hbx : base x.1 = 0 := congrArg Subtype.val hx
    have h0 : γ * ‖x.1‖ ≤ 0 := by
      have := hcoerc x.1 x.2
      rwa [hbx, norm_zero] at this
    have hnx : ‖x.1‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right h0 hγ) (norm_nonneg x.1)
    exact Subtype.ext (norm_eq_zero.mp hnx)
  have hbaseLin_surj : Function.Surjective baseLin :=
    LinearMap.injective_iff_surjective.mp hbaseLin_inj
  let E : H ≃ₗ[ℝ] H := LinearEquiv.ofBijective baseLin ⟨hbaseLin_inj, hbaseLin_surj⟩
  let v : Fin p → H := fun i =>
    ⟨fun k => (if k = i then (1 : ℝ) else 0) - 1 / (p : ℝ), by
      show (∑ k : Fin p, ((if k = i then (1 : ℝ) else 0) - 1 / (p : ℝ))) = 0
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [Finset.mem_univ, ↓reduceIte]
      field_simp [hp_ne]
      ring⟩
  have hv_sum : (∑ i : Fin p, v i) = 0 := by
    ext k
    rw [Submodule.coe_sum, Finset.sum_apply]
    simp only [v, Finset.sum_sub_distrib, Finset.sum_ite_eq Finset.univ k, Finset.mem_univ,
      ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ZeroMemClass.coe_zero, Pi.zero_apply]
    field_simp [hp_ne]
    ring
  have hy_decomp : ∀ y : H, y = ∑ i : Fin p, y.1 i • v i := by
    intro y
    ext k
    rw [Submodule.coe_sum, Finset.sum_apply]
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, v, mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin p, y.1 i * (if k = i then (1 : ℝ) else 0)) = y.1 k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        simp [Ne.symm hik]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    have h2 : (∑ i : Fin p, y.1 i * (1 / (p : ℝ))) = 0 := by
      rw [← Finset.sum_mul, show (∑ i, y.1 i) = 0 from y.2, zero_mul]
    rw [h1, h2, sub_zero]
  let u : Fin p → H := fun i => E.symm (v i)
  have hu_sum : (∑ i : Fin p, u i) = 0 := by
    change (∑ i : Fin p, E.symm (v i)) = 0
    rw [← map_sum, hv_sum, map_zero]
  have hbase_u : ∀ i : Fin p, base (u i).1 = (v i).1 := fun i =>
    congrArg Subtype.val (E.apply_symm_apply (v i))
  have hu_norm_lb : ∀ i : Fin p, ((p : ℝ) - 1) / (p : ℝ) ≤ ‖(u i).1‖ := by
    intro i
    have hv_ii : (v i).1 i = ((p : ℝ) - 1) / (p : ℝ) := by
      simp only [v, ↓reduceIte]
      field_simp [hp_ne]
    have hlb_pos : 0 ≤ ((p : ℝ) - 1) / (p : ℝ) := div_nonneg (le_of_lt hp_sub) (le_of_lt hp_pos)
    calc
      ((p : ℝ) - 1) / (p : ℝ) = |(v i).1 i| := by rw [hv_ii, abs_of_nonneg hlb_pos]
      _ ≤ ‖(v i).1‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (v i).1 i
      _ = ‖base (u i).1‖ := by rw [hbase_u i]
      _ ≤ ‖(u i).1‖ := hbase_norm (u i).1
  have hu_norm_pos : ∀ i : Fin p, 0 < ‖(u i).1‖ := fun i =>
    lt_of_lt_of_le (div_pos hp_sub hp_pos) (hu_norm_lb i)
  let c : Fin r → Fin p → ℝ := fun b i => ∑ j, A b j * (u i).1 j
  have hc_sum : ∀ b : Fin r, (∑ i : Fin p, c b i) = 0 := by
    intro b
    change (∑ i, ∑ j, A b j * (u i).1 j) = 0
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum]
    have huj : (∑ i : Fin p, (u i).1 j) = 0 := by
      have := congrFun (congrArg Subtype.val hu_sum) j
      simpa [Submodule.coe_sum, Finset.sum_apply] using this
    rw [huj, mul_zero]
  have hc_l1 : ∀ b : Fin r, (∑ i : Fin p, |c b i|) ≤ 2 / γ := by
    intro b
    classical
    let s : Fin p → ℝ := fun i => if 0 ≤ c b i then 1 else -1
    let avg : ℝ := (∑ k : Fin p, s k) / (p : ℝ)
    let y : H := ⟨fun i => s i - avg, by
      show (∑ i : Fin p, (s i - avg)) = 0
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [avg]
      field_simp [hp_ne]
      ring⟩
    have hs_abs : ∀ i : Fin p, |s i| = 1 := by
      intro i
      dsimp only [s]
      split_ifs <;> norm_num
    have havg_le : |avg| ≤ 1 := by
      dsimp only [avg]
      rw [abs_div, abs_of_pos hp_pos, div_le_one hp_pos]
      calc
        |∑ k : Fin p, s k| ≤ ∑ k : Fin p, |s k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _k : Fin p, (1 : ℝ) := Finset.sum_congr rfl fun k _ => hs_abs k
        _ = (p : ℝ) := by simp
    have hy_norm : ‖y.1‖ ≤ 2 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      rw [Real.norm_eq_abs]
      calc
        |s i - avg| ≤ |s i| + |avg| := abs_sub _ _
        _ ≤ 1 + 1 := by linarith [hs_abs i, havg_le]
        _ = 2 := by norm_num
    let w : H := E.symm y
    have hw_decomp : w = ∑ i : Fin p, y.1 i • u i := by
      calc
        w = E.symm (∑ i : Fin p, y.1 i • v i) := by rw [← hy_decomp y]
        _ = ∑ i : Fin p, y.1 i • E.symm (v i) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => map_smul E.symm _ _
    have hbase_w : base w.1 = y.1 := congrArg Subtype.val (E.apply_symm_apply y)
    have hw_norm : ‖w.1‖ ≤ 2 / γ := by
      have h1 : γ * ‖w.1‖ ≤ 2 := by
        calc
          γ * ‖w.1‖ ≤ ‖base w.1‖ := hcoerc w.1 w.2
          _ = ‖y.1‖ := by rw [hbase_w]
          _ ≤ 2 := hy_norm
      rw [le_div_iff₀' hγ]
      exact h1
    have hsum_eq : (∑ i : Fin p, |c b i|) = ∑ j : Fin p, A b j * w.1 j := by
      have h1 : (∑ i : Fin p, |c b i|) = ∑ i : Fin p, s i * c b i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [s]
        split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
      have h2 : (∑ i : Fin p, s i * c b i) = ∑ i : Fin p, y.1 i * c b i := by
        have hsub : (∑ i : Fin p, y.1 i * c b i) =
            (∑ i : Fin p, s i * c b i) - avg * (∑ i : Fin p, c b i) := by
          simp only [y, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        rw [hsub, hc_sum b, mul_zero, sub_zero]
      have h3 : (∑ i : Fin p, y.1 i * c b i) = ∑ j : Fin p, A b j * w.1 j := by
        have hwj : ∀ j : Fin p, w.1 j = ∑ i : Fin p, y.1 i * (u i).1 j := by
          intro j
          have := congrFun (congrArg Subtype.val hw_decomp) j
          simpa [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul,
            Pi.smul_apply, smul_eq_mul] using this
        calc
          (∑ i : Fin p, y.1 i * c b i) = ∑ i : Fin p, ∑ j : Fin p, y.1 i * (A b j * (u i).1 j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [c]
            rw [Finset.mul_sum]
          _ = ∑ j : Fin p, ∑ i : Fin p, A b j * (y.1 i * (u i).1 j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ j : Fin p, A b j * w.1 j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.mul_sum, hwj j]
      rw [h1, h2, h3]
    calc
      (∑ i : Fin p, |c b i|) = ∑ j : Fin p, A b j * w.1 j := hsum_eq
      _ ≤ |∑ j : Fin p, A b j * w.1 j| := le_abs_self _
      _ ≤ ∑ j : Fin p, |A b j * w.1 j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin p, |A b j| * |w.1 j| := Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j : Fin p, |A b j| * ‖w.1‖ := by
        refine Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm w.1 j) (abs_nonneg _)
      _ = (∑ j : Fin p, |A b j|) * ‖w.1‖ := by rw [Finset.sum_mul]
      _ ≤ 1 * ‖w.1‖ := mul_le_mul_of_nonneg_right (hA b) (norm_nonneg w.1)
      _ = ‖w.1‖ := one_mul _
      _ ≤ 2 / γ := hw_norm
  have htotal : (∑ i : Fin p, ∑ b : Fin r, |c b i|) ≤ (2 * (r : ℝ)) / γ := by
    rw [Finset.sum_comm]
    calc
      (∑ b : Fin r, ∑ i : Fin p, |c b i|) ≤ ∑ _b : Fin r, (2 / γ) :=
        Finset.sum_le_sum fun b _ => hc_l1 b
      _ = (r : ℝ) * (2 / γ) := by simp
      _ = (2 * (r : ℝ)) / γ := by ring
  have havg_exists : ∃ i : Fin p,
      (p : ℝ) * (∑ b : Fin r, |c b i|) ≤ ∑ i' : Fin p, ∑ b : Fin r, |c b i'| := by
    by_contra h
    push Not at h
    have hlt : (∑ i' : Fin p, ∑ b : Fin r, |c b i'|) < ∑ i' : Fin p, ∑ b : Fin r, |c b i'| := by
      have hsum_lt : (∑ _i : Fin p, ∑ i' : Fin p, ∑ b : Fin r, |c b i'|) <
          ∑ i : Fin p, (p : ℝ) * (∑ b : Fin r, |c b i|) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => h i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum] at hsum_lt
      exact lt_of_mul_lt_mul_left hsum_lt (le_of_lt hp_pos)
    exact lt_irrefl _ hlt
  rcases havg_exists with ⟨i, hi_avg⟩
  have hi_bound : (p : ℝ) * (∑ b : Fin r, |c b i|) ≤ (2 * (r : ℝ)) / γ :=
    le_trans hi_avg htotal
  let x : Fin p → ℝ := (‖(u i).1‖)⁻¹ • (u i).1
  refine ⟨i, x, ?_, ?_, ?_, ?_⟩
  · show (∑ j, x j) = 0
    simp only [x, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [show (∑ j, (u i).1 j) = 0 from (u i).2, mul_zero]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hu_norm_pos i)),
      inv_mul_cancel₀ (ne_of_gt (hu_norm_pos i))]
  · intro j hji
    have hbxj : base x j = (‖(u i).1‖)⁻¹ * (v i).1 j := by
      have hlin : base x j = (‖(u i).1‖)⁻¹ * base (u i).1 j := by
        change (∑ k, K j k * ((‖(u i).1‖)⁻¹ * (u i).1 k)) = (‖(u i).1‖)⁻¹ * (∑ k, K j k * (u i).1 k)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hlin, hbase_u i]
    have hvji : |(v i).1 j| = 1 / (p : ℝ) := by
      simp only [v, hji, ↓reduceIte, zero_sub, abs_neg, abs_of_pos (one_div_pos.mpr hp_pos)]
    have habs : |base x j| = (1 / (p : ℝ)) / ‖(u i).1‖ := by
      rw [hbxj, abs_mul, abs_of_pos (inv_pos.mpr (hu_norm_pos i)), hvji, inv_mul_eq_div]
    have hle_γ : (((p : ℝ) - 1) * γ) * |base x j| ≤ γ := by
      rw [habs, ← mul_div_assoc, div_le_iff₀ (hu_norm_pos i)]
      have := mul_le_mul_of_nonneg_left (hu_norm_lb i) (le_of_lt hγ)
      have heq : (((p : ℝ) - 1) * γ) * (1 / (p : ℝ)) = γ * (((p : ℝ) - 1) / (p : ℝ)) := by ring
      rw [heq]
      exact this
    exact le_trans hle_γ (le_max_left _ _)
  · intro b
    have hAx : (∑ j, A b j * x j) = (‖(u i).1‖)⁻¹ * c b i := by
      change (∑ j, A b j * ((‖(u i).1‖)⁻¹ * (u i).1 j)) = (‖(u i).1‖)⁻¹ * (∑ j, A b j * (u i).1 j)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have habs : |∑ j, A b j * x j| = |c b i| / ‖(u i).1‖ := by
      rw [hAx, abs_mul, abs_of_pos (inv_pos.mpr (hu_norm_pos i)), inv_mul_eq_div]
    have hp1 : (p : ℝ) - 1 ≤ (p : ℝ) * ‖(u i).1‖ := by
      have := mul_le_mul_of_nonneg_left (hu_norm_lb i) (le_of_lt hp_pos)
      rwa [mul_div_cancel₀ _ hp_ne] at this
    have h2 : (p : ℝ) * (γ * |c b i|) ≤ 2 * (r : ℝ) := by
      have hcb : |c b i| ≤ ∑ b' : Fin r, |c b' i| :=
        Finset.single_le_sum (f := fun b' => |c b' i|) (fun b' _ => abs_nonneg _) (Finset.mem_univ b)
      have hpcb : (p : ℝ) * |c b i| ≤ (2 * (r : ℝ)) / γ :=
        le_trans (mul_le_mul_of_nonneg_left hcb (le_of_lt hp_pos)) hi_bound
      have := (le_div_iff₀ hγ).mp hpcb
      linarith
    have h3 : (((p : ℝ) - 1) * γ) * |c b i| ≤ (2 * (r : ℝ)) * ‖(u i).1‖ := by
      calc
        (((p : ℝ) - 1) * γ) * |c b i| = ((p : ℝ) - 1) * (γ * |c b i|) := by ring
        _ ≤ ((p : ℝ) * ‖(u i).1‖) * (γ * |c b i|) :=
          mul_le_mul_of_nonneg_right hp1 (mul_nonneg (le_of_lt hγ) (abs_nonneg _))
        _ = ((p : ℝ) * (γ * |c b i|)) * ‖(u i).1‖ := by ring
        _ ≤ (2 * (r : ℝ)) * ‖(u i).1‖ :=
          mul_le_mul_of_nonneg_right h2 (le_of_lt (hu_norm_pos i))
    have hle_2r : (((p : ℝ) - 1) * γ) * |∑ j, A b j * x j| ≤ 2 * (r : ℝ) := by
      rw [habs, ← mul_div_assoc, div_le_iff₀ (hu_norm_pos i)]
      exact h3
    exact le_trans hle_2r (le_max_right _ _)
