import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3363.Scale


open Filter Finset
open scoped Topology

def level (r t : ℕ) : ℕ := (range t).sum (fun j ↦ r^j)

theorem level_succ (r t : ℕ) : level r (t+1) = level r t*r+1 := by
  simpa [level, mul_comm] using (geom_sum_succ (x := r) (n := t))

theorem level_strictMono {r : ℕ} (hr : 0 < r) : StrictMono (level r) := by
  refine strictMono_nat_of_lt_succ (fun t ↦ ?_)
  unfold level
  rw [sum_range_succ]
  exact Nat.lt_add_of_pos_right (Nat.pow_pos hr)

noncomputable def intensity (r : ℕ) (p : ℝ) (m t : ℕ) : ℝ :=
  (m : ℝ)^(level r t) * p^(level r (t+1))

theorem intensity_eq (r : ℕ) (p : ℝ) (m t : ℕ) :
    intensity r p m t = p * ((m : ℝ)*p^r)^(level r t) := by
  rw [intensity, level_succ, pow_succ, mul_pow, ← pow_mul, Nat.mul_comm]
  ring

theorem pin_scale (r : ℕ) (p : ℝ) (m t : ℕ) :
    (m : ℝ) * (intensity r p m t)^r = ((m : ℝ)*p^r)^(level r (t+1)) := by
  calc
    _ = (m : ℝ)^(level r t*r+1) * p^(level r (t+1)*r) := by
      rw [intensity, mul_pow, ← pow_mul, ← pow_mul, pow_succ]
      ring
    _ = _ := by rw [← level_succ, mul_pow, ← pow_mul, Nat.mul_comm r]

theorem intensity_power (r : ℕ) (p : ℝ) (m k t : ℕ) (hkt : level r k ≤ level r t) :
    (intensity r p m k)^(level r t) =
      p^(level r t-level r k) * (intensity r p m t)^(level r k) := by
  let B : ℝ := (m : ℝ)*p^r
  simp only [intensity_eq]
  change (p*B^(level r k))^(level r t) = p^(level r t-level r k)*(p*B^(level r t))^(level r k)
  rw [mul_pow p (B^level r k) (level r t), mul_pow p (B^level r t) (level r k),
    ← pow_mul B (level r k) (level r t), ← pow_mul B (level r t) (level r k)]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hkt, Nat.mul_comm (level r k)]

private theorem tendsto_zero_of_pow {f : ℕ → ℝ} {b : ℕ}
    (hf : ∀ᶠ m in atTop, 0 ≤ f m)
    (hpow : Tendsto (fun m ↦ (f m)^b) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun y hy ↦ hf.mono (fun _ h ↦ hy.trans_le h), fun y hy ↦ ?_⟩
  filter_upwards [hpow.eventually_lt_const (pow_pos hy b)] with m hm
  exact lt_of_not_ge (fun h ↦ (not_lt_of_ge (pow_le_pow_left₀ hy.le h b)) hm)

theorem log_pow_div_pow (l a : ℕ) (ha : 0 < a) :
    Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)^l / (m : ℝ)^a) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (l : ℝ) (by exact_mod_cast ha :
    0 < (a : ℝ))).tendsto_div_nhds_zero
  simpa only [Real.rpow_natCast, Function.comp_def] using
    h.comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem p_log_pow {p : ℕ → ℝ} {a b : ℕ} {c : ℝ} (ha : 0 < a)
    (hp : ∀ m, 0 ≤ p m)
    (hc : Tendsto (fun m : ℕ ↦ 2 * (m : ℝ)^a * (p m)^b - Real.log (m : ℝ)) atTop (𝓝 c))
    (l : ℕ) : Tendsto (fun m : ℕ ↦ p m * Real.log (m : ℝ)^l) atTop (𝓝 0) := by
  have hlog : ∀ᶠ m : ℕ in atTop, 0 ≤ Real.log (m : ℝ) :=
    (eventually_ge_atTop 1).mono (fun m hm ↦ Real.log_nonneg (by exact_mod_cast hm))
  refine tendsto_zero_of_pow (b := b)
    (hlog.mono (fun m hm ↦ mul_nonneg (hp m) (pow_nonneg hm _))) ?_
  have hfirst := hc.mul (log_pow_div_pow (l*b) a ha)
  rw [mul_zero] at hfirst
  have hall := (hfirst.add (log_pow_div_pow (l*b+1) a ha)).div_const 2
  simp only [add_zero, zero_div] at hall
  refine hall.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  rw [pow_succ _ (l*b), mul_pow, ← pow_mul]
  have hmp : 0 < (m : ℝ) := by exact_mod_cast hm
  field_simp
  ring

theorem prior_intensity {r t k : ℕ} (hr : 0 < r) (hkt : k < t)
    {p : ℕ → ℝ} (hp : ∀ m, 0 ≤ p m ∧ p m ≤ 1) {c : ℝ}
    (hc : Tendsto (fun m : ℕ ↦ 2 * intensity r (p m) m t - Real.log (m : ℝ))
      atTop (𝓝 c)) (l : ℕ) :
    Tendsto (fun m : ℕ ↦ intensity r (p m) m k * Real.log (m : ℝ)^l) atTop (𝓝 0) := by
  have ht : 0 < level r t := by
    simpa [level] using (level_strictMono hr (show 0 < t by omega))
  have hkt' := level_strictMono hr hkt
  have hpow := p_log_pow (a := level r t) (b := level r (t+1)) ht
    (fun m ↦ (hp m).1) (by
      convert hc using 2
      unfold intensity
      ring) (level r k + l*level r t)
  have hlog : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_zero_of_pow (b := level r t) ?_ (squeeze_zero' ?_ ?_ hpow)
  · filter_upwards [hlog.eventually_ge_atTop 0] with m hm
    have hp0 := (hp m).1
    exact mul_nonneg (by unfold intensity; positivity) (pow_nonneg hm _)
  · filter_upwards [hlog.eventually_ge_atTop 0] with m hm
    have hp0 := (hp m).1
    exact pow_nonneg (mul_nonneg (by unfold intensity; positivity) (pow_nonneg hm _)) _
  · filter_upwards [hc.eventually_lt_const (show c < c+1 by linarith),
      hlog.eventually_ge_atTop (max 0 (c+1))] with m hc' hlog'
    have hlog0 : 0 ≤ Real.log (m : ℝ) := (le_max_left _ _).trans hlog'
    have htbound : intensity r (p m) m t ≤ Real.log (m : ℝ) := by
      have hbound : c+1 ≤ Real.log (m : ℝ) := (le_max_right _ _).trans hlog'
      linarith
    rw [mul_pow, ← pow_mul, intensity_power _ _ _ _ _ hkt'.le, pow_add, ← mul_assoc (p m)]
    have hpgap : (p m)^(level r t-level r k) ≤ p m := by
      conv_rhs => rw [← pow_one (p m)]
      exact pow_le_pow_of_le_one (hp m).1 (hp m).2 (by omega)
    have hIt : 0 ≤ intensity r (p m) m t := by
      have hp0 := (hp m).1
      unfold intensity
      positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul hpgap
      (pow_le_pow_left₀ hIt htbound _) (pow_nonneg hIt _) (hp m).1) (pow_nonneg hlog0 _)

theorem base_growth {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    {p : ℕ → ℝ} (hp : ∀ m, 0 ≤ p m) {c : ℝ}
    (hc : Tendsto (fun m : ℕ ↦ 2 * intensity r (p m) m t - Real.log (m : ℝ))
      atTop (𝓝 c)) (l : ℕ) :
    Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)^l / ((m : ℝ)*(p m)^r)) atTop (𝓝 0) := by
  have ha : 0 < level r t := by simpa [level] using level_strictMono hr ht
  have hlog : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hI : Tendsto (fun m : ℕ ↦ intensity r (p m) m t) atTop atTop := by
    refine tendsto_atTop.2 (fun z ↦ ?_)
    filter_upwards [(hc.add_atTop hlog).eventually_ge_atTop (2*z)] with m hm
    linarith
  have hpl := p_log_pow (a := level r t) (b := level r (t+1)) ha hp (by
    convert hc using 2
    unfold intensity
    ring) (l*level r t)
  have hB : ∀ᶠ m : ℕ in atTop, 0 < (m : ℝ)*(p m)^r := by
    filter_upwards [hI.eventually_ge_atTop 1] with m hm
    by_contra! hn
    have hp0 := hp m
    have h0 : (m : ℝ)*(p m)^r = 0 := le_antisymm hn (by positivity)
    rw [intensity_eq,h0,zero_pow ha.ne',mul_zero] at hm
    norm_num at hm
  apply tendsto_zero_of_pow (b := level r t)
  · filter_upwards [hlog.eventually_ge_atTop 0,hB] with m hm hpos
    exact div_nonneg (pow_nonneg hm _) hpos.le
  · have hratio := hpl.mul hI.inv_tendsto_atTop
    simp only [mul_zero] at hratio
    refine hratio.congr' ?_
    filter_upwards [hB,hI.eventually_ge_atTop 1] with m hpos hint
    change p m * Real.log (m : ℝ)^(l*level r t) * (intensity r (p m) m t)⁻¹ =
      (Real.log (m : ℝ)^l / ((m : ℝ)*(p m)^r))^(level r t)
    have hp' : p m ≠ 0 := by
      intro he
      rw [intensity_eq,he,zero_mul] at hint
      norm_num at hint
    rw [intensity_eq, div_pow, ← pow_mul]
    field_simp [hpos.ne']

theorem log_one_sub_error {p : ℝ} (hhalf : p ≤ 1/2) :
    |Real.log (1-p) + p| ≤ 2*p^2 := by
  have hpos : 0 < 1-p := by linarith
  have hup := Real.log_le_sub_one_of_pos hpos
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hinv
  rw [abs_of_nonpos (by linarith)]
  have hid : (1-p)⁻¹ - 1 - p = p^2/(1-p) := by
    field_simp
    ring
  have hfrac : p^2/(1-p) ≤ 2*p^2 := by
    apply (div_le_iff₀ hpos).2
    nlinarith [mul_nonneg (sq_nonneg p) (show 0 ≤ 1-2*p by linarith)]
  calc
    _ ≤ (1-p)⁻¹-1-p := by linarith
    _ = p^2/(1-p) := hid
    _ ≤ _ := hfrac

theorem miss_probability {p : ℕ → ℝ}
    (hp₀ : Tendsto p atTop (𝓝 0))
    (hplog : Tendsto (fun m : ℕ ↦ p m * Real.log (m : ℝ)) atTop (𝓝 0))
    {N : ℕ → ℕ} {c : ℝ}
    (hc : Tendsto (fun m : ℕ ↦ 2 * (N m : ℝ) * p m - Real.log (m : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ) * (1-p m)^(N m)) atTop
      (𝓝 (Real.exp (-c/2))) := by
  have hbound : Tendsto (fun m : ℕ ↦ 2 * (N m : ℝ) * (p m)^2) atTop (𝓝 0) := by
    have ht := (hp₀.mul hc).add hplog
    simp only [zero_mul, zero_add] at ht
    exact ht.congr' (Eventually.of_forall (fun m ↦ by ring))
  have herr : Tendsto (fun m : ℕ ↦ (N m : ℝ) * (Real.log (1-p m)+p m)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_ hbound
    filter_upwards [hp₀.eventually_le_const (by norm_num : (0 : ℝ) < 1/2)] with m hm
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ (N m : ℝ) * (2*(p m)^2) :=
        mul_le_mul_of_nonneg_left (log_one_sub_error hm) (Nat.cast_nonneg _)
      _ = _ := by ring
  have ht := (hc.neg.div_const 2).add herr
  rw [add_zero] at ht
  have he := Real.continuous_exp.continuousAt.tendsto.comp ht
  refine he.congr' ?_
  filter_upwards [hp₀.eventually_le_const (by norm_num : (0 : ℝ) < 1/2),
    eventually_gt_atTop (0 : ℕ)] with m hm hn
  change Real.exp (-(2*(N m : ℝ)*p m-Real.log (m : ℝ))/2 +
    (N m : ℝ)*(Real.log (1-p m)+p m)) = _
  have hp' : 0 < 1-p m := by linarith
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hn
  rw [show -(2*(N m : ℝ)*p m-Real.log (m : ℝ))/2 +
    (N m : ℝ)*(Real.log (1-p m)+p m) =
    Real.log (Real.sqrt (m : ℝ)) + (N m : ℝ)*Real.log (1-p m) by
      rw [Real.log_sqrt hm'.le]
      ring]
  rw [Real.exp_add, Real.exp_log (Real.sqrt_pos.2 hm'), Real.exp_nat_mul, Real.exp_log hp']

end PEqualNP.Outside.L_lib_3363.Scale

namespace PEqualNP.Outside.L_lib_3363.PinCaps

open Filter Topology


theorem hit_bound (n : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 ≤ (n : ℝ) * p - (1 - (1 - p) ^ n) ∧
      (n : ℝ) * p - (1 - (1 - p) ^ n) ≤ ((n : ℝ) * p) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh : 0 ≤ 1 - (1 - p) ^ n :=
      sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp₁) (by linarith))
    have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mp ih.1) hp₀
    have heq : ((n + 1 : ℕ) : ℝ) * p - (1 - (1 - p) ^ (n + 1)) =
        ((n : ℝ) * p - (1 - (1 - p) ^ n)) + p * (1 - (1 - p) ^ n) := by
      rw [Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    rw [heq, Nat.cast_succ]
    constructor
    · exact add_nonneg ih.1 (mul_nonneg hp₀ hh)
    · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg p), sq_nonneg p, ih.2]

theorem scaled_hit_error {p B L : ℕ → ℝ} {N : ℕ → ℕ}
    (hpr : ∀ m, 0 ≤ p m ∧ p m ≤ 1)
    (hpos : ∀ᶠ m in atTop, 0 < p m * B m ∧ 0 ≤ L m)
    (hNB : Tendsto (fun m => (N m : ℝ) / B m) atTop (𝓝 1))
    (hLB : Tendsto (fun m => L m * (p m * B m)) atTop (𝓝 0)) :
    Tendsto (fun m => L m * ((N m : ℝ) / B m -
      (1 - (1 - p m) ^ N m) / (p m * B m))) atTop (𝓝 0) := by
  have hupper : Tendsto (fun m => (L m * (p m * B m)) * ((N m : ℝ) / B m) ^ 2)
      atTop (𝓝 0) := by
    simpa using hLB.mul (hNB.pow 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hpos] with m hm
    have hB : B m ≠ 0 := by
      intro hz
      simp [hz] at hm
    have hrewrite : (N m : ℝ) / B m - (1 - (1 - p m) ^ N m) / (p m * B m) =
        ((N m : ℝ) * p m - (1 - (1 - p m) ^ N m)) / (p m * B m) := by
      field_simp [hB, (show p m ≠ 0 from left_ne_zero_of_mul hm.1.ne')]
    rw [hrewrite]
    exact mul_nonneg hm.2 (div_nonneg (hit_bound _ (hpr m).1 (hpr m).2).1 hm.1.le)
  · filter_upwards [hpos] with m hm
    have hB : B m ≠ 0 := by
      intro hz
      simp [hz] at hm
    have hp : p m ≠ 0 := left_ne_zero_of_mul hm.1.ne'
    have hleft : (N m : ℝ) / B m - (1 - (1 - p m) ^ N m) / (p m * B m) =
        ((N m : ℝ) * p m - (1 - (1 - p m) ^ N m)) / (p m * B m) := by
      field_simp [hB, hp]
    have hright : (p m * B m) * ((N m : ℝ) / B m) ^ 2 =
        ((N m : ℝ) * p m) ^ 2 / (p m * B m) := by
      field_simp [hB, hp]
    rw [hleft, mul_assoc, hright]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hit_bound _ (hpr m).1 (hpr m).2).2 hm.1.le) hm.2

theorem scaled_pow_about_one {L x : ℕ → ℝ} {c : ℝ}
    (hx : Tendsto x atTop (𝓝 1))
    (hc : Tendsto (fun m => L m * (x m - 1)) atTop (𝓝 c)) (r : ℕ) :
    Tendsto (fun m => L m * (x m ^ r - 1)) atTop (𝓝 ((r : ℝ) * c)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := (ih.mul hx).add hc
    convert h using 1
    · funext m
      rw [pow_succ]
      ring
    · push_cast
      ring

noncomputable def rounded (b l k : ℝ) : ℕ :=
  ⌊b * (1 + k / l)⌋₊

theorem scaled_rounded {B L : ℕ → ℝ} (k : ℝ) (shift : ℕ)
    (hB : ∀ᶠ m in atTop, 0 < B m) (hL : Tendsto L atTop atTop)
    (hLB : Tendsto (fun m => L m / B m) atTop (𝓝 0)) :
    Tendsto (fun m => L m * (((rounded (B m) (L m) k + shift : ℕ) : ℝ) / B m - 1))
      atTop (𝓝 k) := by
  have hnear : ∀ᶠ m in atTop, |k| + 1 < L m :=
    hL.eventually (eventually_gt_atTop (|k| + 1))
  have h_low := (hLB.const_mul ((shift : ℝ) - 1)).const_add k
  have h_high := (hLB.const_mul (shift : ℝ)).const_add k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using h_low) (by simpa using h_high) ?_ ?_
  all_goals
    filter_upwards [hB, hnear] with m hb hbig
    have hbig' : 0 < L m := by linarith [abs_nonneg k]
    let t := B m * (1 + k / L m)
    have ht : 0 ≤ t := mul_nonneg hb.le (by
      have hk : -1 ≤ k / L m := (le_div_iff₀ hbig').2 (by linarith [neg_abs_le k])
      linarith)
    have hround := Nat.floor_le ht
    have hround' := Nat.lt_floor_add_one t
    have hscale : 0 ≤ L m / B m := div_nonneg hbig'.le hb.le
    have heq : L m * (((rounded (B m) (L m) k + shift : ℕ) : ℝ) / B m - 1) =
        k + L m / B m * ((⌊t⌋₊ : ℝ) + (shift : ℝ) - t) := by
      rw [Nat.cast_add]
      change L m * (((⌊t⌋₊ : ℝ) + (shift : ℝ)) / B m - 1) = _
      unfold t
      field_simp [hb.ne', hbig'.ne']
      ring
    rw [heq]
  · have hshift : (shift : ℝ) - 1 ≤ (⌊t⌋₊ : ℝ) + (shift : ℝ) - t := by linarith
    have h := mul_le_mul_of_nonneg_left hshift hscale
    nlinarith
  · have hshift : (⌊t⌋₊ : ℝ) + (shift : ℝ) - t ≤ (shift : ℝ) := by linarith
    have h := mul_le_mul_of_nonneg_left hshift hscale
    nlinarith

theorem tends_one_of_scaled_tends {L x : ℕ → ℝ} {k : ℝ}
    (hL : Tendsto L atTop atTop) (h : Tendsto (fun m => L m * (x m - 1)) atTop (𝓝 k)) :
    Tendsto x atTop (𝓝 1) := by
  have hsmall := (tendsto_inv_atTop_zero.comp hL).mul h
  have hdiff : Tendsto (fun m => x m - 1) atTop (𝓝 0) := by
    apply (show Tendsto (fun m => (L m)⁻¹ * (L m * (x m - 1))) atTop (𝓝 0) by
      simpa only [Function.comp_apply, zero_mul] using hsmall).congr'
    filter_upwards [hL.eventually (eventually_gt_atTop (0 : ℝ))] with m hm
    rw [← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]
  simpa using hdiff.add_const 1

theorem rounded_hit_relative {p B L : ℕ → ℝ} (k : ℝ) (r : ℕ)
    (hpr : ∀ m, 0 ≤ p m ∧ p m ≤ 1)
    (hB : ∀ᶠ m in atTop, 0 < B m) (hp : ∀ᶠ m in atTop, 0 < p m)
    (hL : Tendsto L atTop atTop)
    (hLB : Tendsto (fun m => L m / B m) atTop (𝓝 0))
    (hLpB : Tendsto (fun m => L m * (p m * B m)) atTop (𝓝 0)) :
    Tendsto (fun m => L m * (
      ((1 - (1 - p m) ^ (rounded (B m) (L m) k + 1)) / (p m * B m)) ^ r - 1))
      atTop (𝓝 ((r : ℝ) * k)) := by
  let N : ℕ → ℕ := fun m => rounded (B m) (L m) k + 1
  let hit : ℕ → ℝ := fun m => (1 - (1 - p m) ^ N m) / (p m * B m)
  have hrounded := scaled_rounded k 1 hB hL hLB
  have hpos : ∀ᶠ m in atTop, 0 < p m * B m ∧ 0 ≤ L m := by
    filter_upwards [hB, hp, hL.eventually (eventually_ge_atTop (0 : ℝ))] with m hb hp hL
    exact ⟨mul_pos hp hb, hL⟩
  have hhit : Tendsto (fun m => L m * (hit m - 1)) atTop (𝓝 k) := by
    have hdiff := scaled_hit_error hpr hpos (tends_one_of_scaled_tends hL hrounded) hLpB
    refine (show Tendsto (fun m => L m * ((N m : ℝ) / B m - 1) -
        L m * ((N m : ℝ) / B m - hit m)) atTop (𝓝 k) by
      simpa only [sub_zero] using hrounded.sub hdiff).congr (fun m => by ring)
  exact scaled_pow_about_one (tends_one_of_scaled_tends hL hhit) hhit r

end PEqualNP.Outside.L_lib_3363.PinCaps

namespace PEqualNP.Outside.L_lib_3363.PinObservation

open Filter Topology


noncomputable def mass (p : ℝ) (n k : ℕ) : ℝ :=
  p ^ k * (1 - p) ^ (n - k)

theorem mass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n k : ℕ) :
    0 ≤ mass p n k :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)

theorem mass_pgf {α : Type*} (s : Finset α) (p z : ℝ) :
    (∑ t ∈ s.powerset, mass p s.card t.card * z ^ t.card) =
      (p * z + (1 - p)) ^ s.card := by
  rw [Finset.sum_powerset_apply_card (fun k => mass p s.card k * z ^ k), add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [nsmul_eq_mul, mul_pow]
  unfold mass
  ring

theorem mass_total {α : Type*} (s : Finset α) (p : ℝ) :
    (∑ t ∈ s.powerset, mass p s.card t.card) = 1 := by
  simpa using (mass_pgf s p 1)

theorem mass_pgf_derivative {α : Type*} (s : Finset α) (p z : ℝ) :
    (∑ t ∈ s.powerset, mass p s.card t.card *
      ((t.card : ℝ) * z ^ (t.card - 1))) =
      (s.card : ℝ) * (p * z + (1 - p)) ^ (s.card - 1) * p := by
  have hl : HasDerivAt (fun y : ℝ =>
      ∑ t ∈ s.powerset, mass p s.card t.card * y ^ t.card)
      (∑ t ∈ s.powerset, mass p s.card t.card * ((t.card : ℝ) * z ^ (t.card - 1))) z :=
    HasDerivAt.fun_sum fun t _ =>
      (hasDerivAt_pow t.card z).const_mul (mass p s.card t.card)
  have h_aff : HasDerivAt (fun y : ℝ => p * y + (1 - p)) p z := by
    simpa using ((hasDerivAt_id z).const_mul p).add_const (1 - p)
  rw [funext (mass_pgf s p)] at hl
  exact hl.unique (h_aff.fun_pow s.card)

theorem mass_first_moment {α : Type*} (s : Finset α) (p : ℝ) :
    (∑ t ∈ s.powerset, mass p s.card t.card * (t.card : ℝ)) = (s.card : ℝ) * p := by
  simpa using (mass_pgf_derivative s p 1)

theorem mul_nat_pred_cast (n : ℕ) :
    (n : ℝ) * ((n - 1 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  cases n <;> push_cast <;> ring

theorem mass_second_factorial_moment {α : Type*} (s : Finset α) (p : ℝ) :
    (∑ t ∈ s.powerset, mass p s.card t.card *
      ((t.card : ℝ) * ((t.card : ℝ) - 1))) =
      ((s.card : ℝ) * ((s.card : ℝ) - 1)) * p ^ 2 := by
  have hl : HasDerivAt (fun y : ℝ => ∑ t ∈ s.powerset,
      mass p s.card t.card * ((t.card : ℝ) * y ^ (t.card - 1)))
      (∑ t ∈ s.powerset, mass p s.card t.card *
        ((t.card : ℝ) * ((t.card : ℝ) - 1))) 1 := by
    refine HasDerivAt.fun_sum fun t _ => ?_
    simpa [mul_nat_pred_cast] using
      (((hasDerivAt_pow (t.card - 1) (1 : ℝ)).const_mul (t.card : ℝ)).const_mul
        (mass p s.card t.card))
  have h_aff : HasDerivAt (fun y : ℝ => p * y + (1 - p)) p 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).const_mul p).add_const (1 - p)
  have hr : HasDerivAt (fun y : ℝ =>
      (s.card : ℝ) * (p * y + (1 - p)) ^ (s.card - 1) * p)
      (((s.card : ℝ) * ((s.card : ℝ) - 1)) * p ^ 2) 1 := by
    convert (((h_aff.fun_pow (s.card - 1)).const_mul (s.card : ℝ)).mul_const p) using 1
    simp only [mul_one, add_sub_cancel, one_pow]
    rw [show (s.card : ℝ) * (((s.card - 1 : ℕ) : ℝ) * p) * p =
        ((s.card : ℝ) * ((s.card - 1 : ℕ) : ℝ)) * p ^ 2 by ring, mul_nat_pred_cast]
  rw [funext (mass_pgf_derivative s p)] at hl
  exact hl.unique hr

theorem mass_variance {α : Type*} (s : Finset α) (p : ℝ) :
    (∑ t ∈ s.powerset, mass p s.card t.card *
      ((t.card : ℝ) - (s.card : ℝ) * p) ^ 2) = (s.card : ℝ) * p * (1 - p) := by
  let μ : ℝ := (s.card : ℝ) * p
  calc
    _ = (∑ t ∈ s.powerset, mass p s.card t.card *
        ((t.card : ℝ) * ((t.card : ℝ) - 1))) +
        (1 - 2 * μ) * (∑ t ∈ s.powerset, mass p s.card t.card * (t.card : ℝ)) +
        μ ^ 2 * (∑ t ∈ s.powerset, mass p s.card t.card) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          change mass p s.card t.card * ((t.card : ℝ) - μ) ^ 2 = _
          ring
    _ = _ := by
      rw [mass_second_factorial_moment, mass_first_moment, mass_total]
      dsimp only [μ]
      ring

theorem mass_square_about {α : Type*} (s : Finset α) (p c : ℝ) :
    (∑ t ∈ s.powerset, mass p s.card t.card * ((t.card : ℝ) - c) ^ 2) =
      (s.card : ℝ) * p * (1 - p) + ((s.card : ℝ) * p - c) ^ 2 := by
  let μ : ℝ := (s.card : ℝ) * p
  have hmean : (∑ t ∈ s.powerset, mass p s.card t.card * ((t.card : ℝ) - μ)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, mass_total, mass_first_moment]
    simp [μ]
  calc
    _ = (∑ t ∈ s.powerset, mass p s.card t.card * ((t.card : ℝ) - μ) ^ 2) +
        (2 * (μ - c)) * (∑ t ∈ s.powerset, mass p s.card t.card * ((t.card : ℝ) - μ)) +
        (μ - c) ^ 2 * (∑ t ∈ s.powerset, mass p s.card t.card) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun t _ => by ring
    _ = _ := by
      rw [hmean, mass_total, mass_variance]
      simp [μ]

theorem double_mass_total {α β : Type*} (s : Finset α) (t : Finset β) (p : ℝ) :
    (∑ a ∈ s.powerset, mass p s.card a.card *
      (∑ h ∈ t.powerset, mass p t.card h.card)) = 1 := by
  simp only [mass_total, mul_one]

noncomputable def upperTail (d r : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1),
    if r ≤ k then (d.choose k : ℝ) * mass p d k else 0

theorem scaled_upperTail {d r : ℕ} {p S : ℕ → ℝ} {a : ℝ}
    (hp : Tendsto p atTop (𝓝 0))
    (ha : Tendsto (fun n => S n * p n) atTop (𝓝 a)) :
    Tendsto (fun n => S n ^ r * upperTail d r (p n)) atTop
      (𝓝 ((d.choose r : ℝ) * a ^ r)) := by
  let f : ℕ → ℕ → ℝ := fun k n =>
    S n ^ r * (if r ≤ k then (d.choose k : ℝ) * mass (p n) d k else 0)
  let g : ℕ → ℝ := fun k => if k = r then (d.choose r : ℝ) * a ^ r else 0
  have hterm (k : ℕ) : Tendsto (f k) atTop (𝓝 (g k)) := by
    by_cases h : r ≤ k
    · have hsub (n : ℕ) : p n ^ k = p n ^ r * p n ^ (k - r) := by
        rw [← pow_add, Nat.add_sub_of_le h]
      have hav := (((tendsto_const_nhds (x := (d.choose k : ℝ))).mul
        (ha.pow r)).mul (hp.pow (k - r))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hp |>.pow (d - k))
      have heq (n : ℕ) :
          f k n = (d.choose k : ℝ) * (S n * p n) ^ r *
            p n ^ (k - r) * (1 - p n) ^ (d - k) := by
        simp only [f, ite_eq_left h, mass, hsub n, mul_pow]
        ring
      rw [show f k = _ from funext heq]
      by_cases hkr : k = r
      · simpa [g, hkr] using hav
      · have hkr' : k - r ≠ 0 := by omega
        simpa [g, hkr, hkr'] using hav
    · have hkr : k ≠ r := by omega
      simp [f, g, h, hkr]
  have hsum := tendsto_finsetSum (Finset.range (d + 1)) fun k _ => hterm k
  have hlim : (∑ k ∈ Finset.range (d + 1), g k) = (d.choose r : ℝ) * a ^ r := by
    dsimp only [g]
    by_cases hrd : r ≤ d
    · simp [hrd]
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hrd)]
  rw [hlim] at hsum
  simpa only [f, upperTail, Finset.mul_sum] using hsum

theorem binomial_pgf_limit {p : ℕ → ℝ} {a : ℝ} (q : ℕ) (z : ℝ)
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 a)) :
    Tendsto (fun n => (p n * z + (1 - p n)) ^ (q * n)) atTop
      (𝓝 (Real.exp ((q : ℝ) * a * (z - 1)))) := by
  have hp : Tendsto (fun n : ℕ => (n : ℝ) * (p n * (z - 1))) atTop (𝓝 (a * (z - 1))) := by
    simpa only [mul_assoc] using ha.mul_const (z - 1)
  have h := (Real.tendsto_one_add_pow_exp_of_tendsto hp).pow q
  convert h using 1
  · funext n
    rw [← pow_mul, Nat.mul_comm n q]
    congr 1
    ring
  · rw [← Real.exp_nat_mul]
    congr 2
    ring

noncomputable def retain (ok : Prop) (value : ℝ) : ℝ := by
  classical
  exact if ok then value else 0

noncomputable def bad (ok : Prop) : ℝ := by
  classical
  exact if ok then 0 else 1

theorem bad_mass_le_square {α : Type*} (s : Finset α) (μ f : α → ℝ)
    {c ε : ℝ} (hε : 0 < ε) (hμ : ∀ x ∈ s, 0 ≤ μ x) :
    (∑ x ∈ s, μ x * bad (|f x - c| < ε)) ≤
      (∑ x ∈ s, μ x * (f x - c) ^ 2) / ε ^ 2 := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (hμ x hx)
  by_cases h : |f x - c| < ε
  · simpa [bad, h] using
      (div_nonneg (sq_nonneg (f x - c)) (sq_nonneg ε))
  · have hle := pow_le_pow_left₀ hε.le (le_of_not_gt h) 2
    rw [sq_abs] at hle
    simpa [bad, h] using
      ((le_div_iff₀ (sq_pos_of_pos hε)).2 (by simpa using hle) :
        (1 : ℝ) ≤ ((f x - c) ^ 2) / ε ^ 2)

theorem mass_count_bad_limit (q : ℕ) {p : ℕ → ℝ} {a ε : ℝ} (hε : 0 < ε)
    (hp : Tendsto p atTop (𝓝 0)) (hpr : ∀ m, 0 ≤ p m ∧ p m ≤ 1)
    (ha : Tendsto (fun m : ℕ => Real.sqrt (m : ℝ) * p m) atTop (𝓝 a)) :
    Tendsto (fun m : ℕ => ∑ t ∈ (Finset.univ : Finset (Fin q × Fin m)).powerset,
      mass (p m) (q * m) t.card *
        bad (|(t.card : ℝ) / Real.sqrt (m : ℝ) - (q : ℝ) * a| < ε))
      atTop (𝓝 0) := by
  let s (m : ℕ) : Finset (Fin q × Fin m) := Finset.univ
  have hcard (m : ℕ) : (s m).card = q * m := by simp [s]
  let f (m : ℕ) (t : Finset (Fin q × Fin m)) := (t.card : ℝ) / Real.sqrt (m : ℝ)
  let center := (q : ℝ) * a
  let w (m : ℕ) (t : Finset (Fin q × Fin m)) := mass (p m) (q * m) t.card
  let M (m : ℕ) := ∑ t ∈ (s m).powerset, w m t * (f m t - center) ^ 2
  have hmom : Tendsto M atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => (q : ℝ) * p m * (1 - p m)) atTop (𝓝 0) := by
      simpa using (hp.const_mul (q : ℝ)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hp)
    have h2 : Tendsto (fun m : ℕ => ((q : ℝ) * (Real.sqrt (m : ℝ) * p m) - center) ^ 2)
        atTop (𝓝 0) := by
      simpa [center] using (((ha.const_mul (q : ℝ)).sub_const center).pow 2)
    apply (show Tendsto (fun m => (q : ℝ) * p m * (1 - p m) +
        ((q : ℝ) * (Real.sqrt (m : ℝ) * p m) - center) ^ 2) atTop (𝓝 0) by
      simpa only [add_zero] using h1.add h2).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hpos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
    have hs : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
    symm
    calc
      M m = (∑ t ∈ (s m).powerset, mass (p m) (s m).card t.card *
          ((t.card : ℝ) - center * Real.sqrt (m : ℝ)) ^ 2) / Real.sqrt (m : ℝ) ^ 2 := by
        dsimp only [M, w]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hcard, mul_div_assoc]
        dsimp only [f]
        field_simp
      _ = _ := by
        rw [mass_square_about, hcard, Nat.cast_mul]
        generalize hx : Real.sqrt (m : ℝ) = x at hpos hs ⊢
        rw [← hs]
        field_simp [ne_of_gt hpos]
  have hδ : Tendsto (fun m => M m / ε ^ 2) atTop (𝓝 0) := by
    simpa using hmom.div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ ?_ ?_
  · intro m
    exact Finset.sum_nonneg fun t _ =>
      mul_nonneg (mass_nonneg (hpr m).1 (hpr m).2 _ _) (by
        unfold bad
        split <;> positivity)
  · intro m
    exact bad_mass_le_square (s m).powerset (w m) (f m) hε
      (fun t _ => mass_nonneg (hpr m).1 (hpr m).2 _ _)

theorem mass_sandwich {α : Type*} (s : Finset α) (μ : α → ℝ)
    (ok keep : α → Prop) (lo mid hi : α → ℕ) {z : ℝ}
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) (hμ : ∀ x ∈ s, 0 ≤ μ x)
    (horder : ∀ x ∈ s, ok x → keep x ∧ lo x ≤ mid x ∧ mid x ≤ hi x) :
    ((∑ x ∈ s, μ x * z ^ hi x) - (∑ x ∈ s, μ x * bad (ok x)) ≤
        (∑ x ∈ s, μ x * retain (keep x) (z ^ mid x))) ∧
      ((∑ x ∈ s, μ x * retain (keep x) (z ^ mid x)) ≤
        (∑ x ∈ s, μ x * z ^ lo x) + (∑ x ∈ s, μ x * bad (ok x))) := by
  constructor
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (hμ x hx)
    by_cases hok : ok x
    · obtain ⟨hk, _, hhi⟩ := horder x hx hok
      simpa [bad, retain, hok, hk] using
        (pow_le_pow_of_le_one hz₀ hz₁ hhi)
    · have hle : z ^ hi x ≤ 1 := pow_le_one₀ hz₀ hz₁
      have hright : 0 ≤ retain (keep x) (z ^ mid x) := by
        by_cases hk : keep x <;> simp [retain, hk, pow_nonneg hz₀]
      simpa [bad, hok] using (sub_nonpos.mpr hle).trans hright
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hμ x hx)
    by_cases hok : ok x
    · obtain ⟨hk, hlo, _⟩ := horder x hx hok
      simpa [bad, retain, hok, hk] using
        (pow_le_pow_of_le_one hz₀ hz₁ hlo)
    · have hle : retain (keep x) (z ^ mid x) ≤ 1 := by
        by_cases hk : keep x <;> simp [retain, hk, pow_le_one₀ hz₀ hz₁]
      simpa [bad, hok] using hle.trans
        (le_add_of_nonneg_left (pow_nonneg hz₀ (lo x)))

theorem mass_cap_limit {p B L : ℕ → ℝ} (ok : ℕ → ℕ → Prop) {ε : ℝ}
    (hε : 0 < ε) (hpr : ∀ m, 0 ≤ p m ∧ p m ≤ 1)
    (hB : ∀ᶠ m in atTop, 0 < B m) (hμ :
      Tendsto (fun m : ℕ => (m : ℝ) * p m / B m) atTop (𝓝 1))
    (hLB : Tendsto (fun m => L m ^ 2 / B m) atTop (𝓝 0))
    (hgap : ∀ᶠ m in atTop, ∀ k : ℕ, ¬ ok m k →
      ε ≤ |((k : ℝ) - (m : ℝ) * p m) * (L m / B m)|) :
    Tendsto (fun m : ℕ => ∑ t ∈ (Finset.univ : Finset (Fin m)).powerset,
      mass (p m) m t.card * bad (ok m t.card)) atTop (𝓝 0) := by
  let s (m : ℕ) : Finset (Fin m) := Finset.univ
  have hcard (m : ℕ) : (s m).card = m := by simp [s]
  let μ (m : ℕ) : ℝ := (m : ℝ) * p m
  let f (m : ℕ) (k : ℕ) : ℝ := ((k : ℝ) - μ m) * (L m / B m)
  let w (m : ℕ) (t : Finset (Fin m)) := mass (p m) m t.card
  have hpn (m : ℕ) (t : Finset (Fin m)) : 0 ≤ w m t :=
    mass_nonneg (hpr m).1 (hpr m).2 _ _
  have hvar (m : ℕ) :
      (∑ t ∈ (s m).powerset, w m t * (f m t.card - 0) ^ 2) =
        (L m / B m) ^ 2 * (μ m * (1 - p m)) := by
    calc
      _ = (L m / B m) ^ 2 *
          (∑ t ∈ (s m).powerset, mass (p m) (s m).card t.card * ((t.card : ℝ) - μ m) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [f, w]
        rw [hcard]
        ring
      _ = _ := by
        rw [show μ m = ((s m).card : ℝ) * p m by simp [μ, hcard], mass_variance]
  have hu : Tendsto (fun m => (μ m / B m) * (L m ^ 2 / B m) / ε ^ 2) atTop (𝓝 0) := by
    simpa using (hμ.mul hLB).div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact Eventually.of_forall fun m => Finset.sum_nonneg fun t _ =>
      mul_nonneg (hpn m t) (by unfold bad; split <;> positivity)
  · filter_upwards [hB, hgap] with m hb hg
    calc
      _ ≤ (∑ t ∈ (s m).powerset, w m t * bad (|f m t.card - 0| < ε)) := by
        refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hpn m t)
        by_cases ht : ok m t.card
        · simp [bad, ht]
          split <;> positivity
        · have h : ¬ |f m t.card| < ε := by
            simpa only [f, μ, not_lt] using hg t.card ht
          simp [bad, ht, h]
      _ ≤ (∑ t ∈ (s m).powerset, w m t * (f m t.card - 0) ^ 2) / ε ^ 2 :=
        bad_mass_le_square (s m).powerset (w m) (fun t => f m t.card) hε
          (fun t _ => hpn m t)
      _ ≤ _ := by
        rw [hvar]
        apply div_le_div_of_nonneg_right _ (sq_nonneg ε)
        have hpos : 0 ≤ (L m / B m) ^ 2 := sq_nonneg _
        have hmul : μ m * (1 - p m) ≤ μ m := by
          apply mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg m) (hpr m).1)
          linarith [(hpr m).1]
        calc
          _ ≤ (L m / B m) ^ 2 * μ m := mul_le_mul_of_nonneg_left hmul hpos
          _ = _ := by field_simp [hb.ne']

theorem tendsto_mass_sandwich {Ω : ℕ → Type*} (s : (n : ℕ) → Finset (Ω n))
    (μ : (n : ℕ) → Ω n → ℝ) (ok keep : (n : ℕ) → Ω n → Prop)
    (lo mid hi : (n : ℕ) → Ω n → ℕ) {z limit : ℝ}
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) (hμ : ∀ n x, x ∈ s n → 0 ≤ μ n x)
    (horder : ∀ n x, x ∈ s n → ok n x → keep n x ∧ lo n x ≤ mid n x ∧ mid n x ≤ hi n x)
    (hlow : Tendsto (fun n => ∑ x ∈ s n, μ n x * z ^ hi n x) atTop (𝓝 limit))
    (hhigh : Tendsto (fun n => ∑ x ∈ s n, μ n x * z ^ lo n x) atTop (𝓝 limit))
    (hbad : Tendsto (fun n => ∑ x ∈ s n, μ n x * bad (ok n x)) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ x ∈ s n, μ n x * retain (keep n x) (z ^ mid n x))
      atTop (𝓝 limit) := by
  have left := fun n => (mass_sandwich (s n) (μ n) (ok n) (keep n)
    (lo n) (mid n) (hi n) hz₀ hz₁ (hμ n) (horder n)).1
  have right := fun n => (mass_sandwich (s n) (μ n) (ok n) (keep n)
    (lo n) (mid n) (hi n) hz₀ hz₁ (hμ n) (horder n)).2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using hlow.sub hbad)
    (by simpa only [add_zero] using hhigh.add hbad) left right

end PEqualNP.Outside.L_lib_3363.PinObservation

namespace PEqualNP.Outside.L_lib_3363.PinCaps

open Filter Topology
open PEqualNP.Outside.L_lib_3363.Scale


noncomputable def population (r : ℕ) (p : ℕ → ℝ) (m t : ℕ) : ℝ :=
  ((m : ℝ) * p m ^ r) ^ level r t

noncomputable def logSlack (m : ℕ) : ℝ :=
  Real.log (m : ℝ) ^ 2

noncomputable def cap (r : ℕ) (p : ℕ → ℝ) (k : ℝ) (m t : ℕ) : ℕ :=
  if t = 0 then 0 else rounded (population r p m t) (logSlack m) (k * ((r : ℝ) + 1) ^ t)

theorem cap_zero (r : ℕ) (p : ℕ → ℝ) (k : ℝ) (m : ℕ) : cap r p k m 0 = 0 := by
  simp [cap]

theorem log_top : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem logSlack_top : Tendsto logSlack atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [log_top.eventually_ge_atTop (max 1 a)] with m h
  have h1 := (le_max_left (1 : ℝ) a).trans h
  have ha := (le_max_right (1 : ℝ) a).trans h
  dsimp [logSlack]
  nlinarith

section Regime

variable {r D : ℕ} {p : ℕ → ℝ} {c : ℝ}

theorem window_intensity_top
    (hw : Tendsto (fun m : ℕ => 2 * intensity r (p m) m D - Real.log (m : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun m => intensity r (p m) m D) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [(hw.add_atTop log_top).eventually_ge_atTop (2 * a)] with m h
  linarith

theorem eventually_p_pos (hp : ∀ m, 0 ≤ p m)
    (hw : Tendsto (fun m : ℕ => 2 * intensity r (p m) m D - Real.log (m : ℝ)) atTop (𝓝 c)) :
    ∀ᶠ m in atTop, 0 < p m := by
  filter_upwards [(window_intensity_top hw).eventually_ge_atTop 1] with m h
  by_contra! hn
  rw [intensity_eq, le_antisymm hn (hp m), zero_mul] at h
  norm_num at h

theorem intensity_le_log
    (hw : Tendsto (fun m : ℕ => 2 * intensity r (p m) m D - Real.log (m : ℝ)) atTop (𝓝 c)) :
    ∀ᶠ m : ℕ in atTop, intensity r (p m) m D ≤ Real.log (m : ℝ) := by
  filter_upwards [hw.eventually_lt_const (show c < c + 1 by linarith),
    log_top.eventually_ge_atTop (c + 1)] with m he hl
  linarith

variable (hr : 0 < r) (hD : 0 < D) (hp : ∀ m, 0 ≤ p m ∧ p m ≤ 1)
    (hw : Tendsto (fun m : ℕ => 2 * intensity r (p m) m D - Real.log (m : ℝ)) atTop (𝓝 c))

include hr hD hp hw in
theorem eventually_base_one : ∀ᶠ m : ℕ in atTop, 1 ≤ (m : ℝ) * p m ^ r := by
  have hb := base_growth hr hD (fun m => (hp m).1) hw 1
  filter_upwards [hb.eventually_lt_const zero_lt_one, log_top.eventually_ge_atTop 1,
    eventually_p_pos (fun m => (hp m).1) hw, eventually_gt_atTop (0 : ℕ)] with m hh hl hpm hm
  have hpos : 0 < (m : ℝ) * p m ^ r := by positivity
  rw [pow_one, div_lt_iff₀ hpos, one_mul] at hh
  exact hl.trans hh.le

include hr hD hp hw in
theorem eventually_population_pos (t : ℕ) : ∀ᶠ m in atTop, 0 < population r p m t := by
  filter_upwards [eventually_base_one hr hD hp hw] with m hb
  exact pow_pos (zero_lt_one.trans_le hb) _

include hr hD hp hw in
theorem log_div_population {t : ℕ} (ht : 0 < t) (l : ℕ) :
    Tendsto (fun m : ℕ => Real.log (m : ℝ) ^ l / population r p m t) atTop (𝓝 0) := by
  have hlevel : 1 ≤ level r t := by
    have h := level_strictMono hr ht
    have h' : 0 < level r t := by simpa [level] using h
    exact h'
  refine squeeze_zero' ?_ ?_ (base_growth hr hD (fun m => (hp m).1) hw l)
  · filter_upwards [log_top.eventually_ge_atTop 0, eventually_population_pos hr hD hp hw t] with m hl hB
    exact div_nonneg (pow_nonneg hl _) hB.le
  · filter_upwards [log_top.eventually_ge_atTop 0, eventually_base_one hr hD hp hw] with m hl hb
    apply div_le_div_of_nonneg_left (pow_nonneg hl _) (zero_lt_one.trans_le hb)
    conv_lhs => rw [← pow_one ((m : ℝ) * p m ^ r)]
    exact pow_le_pow_right₀ hb hlevel

include hr hD hp hw in
theorem population_div_index {t : ℕ} (htD : t ≤ D) :
    Tendsto (fun m : ℕ => population r p m t / (m : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (base_growth hr hD (fun m => (hp m).1) hw 1)
  · filter_upwards [eventually_population_pos hr hD hp hw t] with m hB
    exact div_nonneg hB.le (Nat.cast_nonneg m)
  · filter_upwards [eventually_base_one hr hD hp hw, intensity_le_log hw,
      eventually_p_pos (fun m => (hp m).1) hw, eventually_gt_atTop (0 : ℕ)] with m hb hi hpm hm
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
    have hpr : (p m)^r ≤ p m := by
      conv_rhs => rw [← pow_one (p m)]
      exact pow_le_pow_of_le_one (hp m).1 (hp m).2 hr
    have hpos : 0 < (m : ℝ) * (p m)^r := by positivity
    calc
      population r p m t / (m : ℝ) ≤ population r p m D / (m : ℝ) := by
        apply div_le_div_of_nonneg_right _ hm'.le
        exact pow_le_pow_right₀ hb ((level_strictMono hr).monotone htD)
      _ = intensity r (p m) m D / ((m : ℝ) * p m) := by
        rw [intensity_eq]
        unfold population
        field_simp
      _ ≤ Real.log (m : ℝ) / ((m : ℝ) * p m) :=
        div_le_div_of_nonneg_right hi (by positivity)
      _ ≤ Real.log (m : ℝ) ^ 1 / ((m : ℝ) * p m ^ r) := by
        rw [pow_one]
        exact div_le_div_of_nonneg_left hlog hpos (mul_le_mul_of_nonneg_left hpr hm'.le)

include hr hD hp hw in
theorem scaled_cap_bias {t : ℕ} (ht : 0 < t) (k : ℝ) (shift : ℕ) :
    Tendsto (fun m => logSlack m * (((cap r p k m t + shift : ℕ) : ℝ) /
      population r p m t - 1)) atTop (𝓝 (k * ((r : ℝ) + 1) ^ t)) := by
  simp only [cap, ite_eq_right ht.ne']
  exact scaled_rounded _ shift (eventually_population_pos hr hD hp hw t) logSlack_top
    (log_div_population hr hD hp hw ht 2)

include hr hD hp hw in
theorem cap_eventually_le_index {t : ℕ} (htD : t ≤ D) (k : ℝ) :
    ∀ᶠ m in atTop, cap r p k m t ≤ m := by
  by_cases ht : t = 0
  · exact Eventually.of_forall fun m => by simp [cap, ht]
  have h1 := tends_one_of_scaled_tends logSlack_top
    (scaled_cap_bias hr hD hp hw (Nat.pos_of_ne_zero ht) k 0)
  have h2 := h1.mul (population_div_index hr hD hp hw htD)
  have hz : Tendsto (fun m : ℕ => (cap r p k m t : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
    refine (show Tendsto (fun m : ℕ =>
        (((cap r p k m t + 0 : ℕ) : ℝ) / population r p m t) *
          (population r p m t / (m : ℝ))) atTop (𝓝 0) by
      simpa only [one_mul] using h2).congr' ?_
    filter_upwards [eventually_population_pos hr hD hp hw t, eventually_gt_atTop (0 : ℕ)] with m hb hm
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    simp only [add_zero]
    field_simp [hb.ne', hm'.ne']
  filter_upwards [hz.eventually_lt_const zero_lt_one, eventually_gt_atTop (0 : ℕ)] with m h hm
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have h' := (div_lt_iff₀ hm').mp h
  exact_mod_cast (show (cap r p k m t : ℝ) ≤ (m : ℝ) by linarith)

include hp hw in
theorem intensity_div_slack :
    Tendsto (fun m => intensity r (p m) m D / logSlack m) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_inv_atTop_zero.comp log_top)
  · exact Eventually.of_forall fun m =>
      div_nonneg (by have hp0 := (hp m).1; unfold intensity; positivity) (sq_nonneg _)
  · filter_upwards [intensity_le_log hw, log_top.eventually_gt_atTop 0] with m hi hl
    change intensity r (p m) m D / Real.log (m : ℝ) ^ 2 ≤ (Real.log (m : ℝ))⁻¹
    calc
      _ ≤ Real.log (m : ℝ) / Real.log (m : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hi (sq_nonneg _)
      _ = _ := by field_simp [hl.ne']

include hr hD hp hw in
theorem cap_window (k : ℝ) :
    Tendsto (fun m : ℕ => 2 * ((cap r p k m D + 1 : ℕ) : ℝ) * p m -
      Real.log (m : ℝ)) atTop (𝓝 c) := by
  have hd : Tendsto (fun m => p m * (((cap r p k m D + 1 : ℕ) : ℝ) - population r p m D))
      atTop (𝓝 0) := by
    refine (show Tendsto (fun m => (intensity r (p m) m D / logSlack m) *
        (logSlack m * (((cap r p k m D + 1 : ℕ) : ℝ) / population r p m D - 1)))
        atTop (𝓝 0) by
      simpa only [zero_mul] using (intensity_div_slack hp hw).mul
        (scaled_cap_bias hr hD hp hw hD k 1)).congr' ?_
    filter_upwards [eventually_population_pos hr hD hp hw D,
      logSlack_top.eventually_gt_atTop 0] with m hb hl
    rw [intensity_eq]
    change (p m * population r p m D / logSlack m) *
        (logSlack m * (((cap r p k m D + 1 : ℕ) : ℝ) / population r p m D - 1)) = _
    field_simp [hb.ne', hl.ne']
  refine (show Tendsto (fun m => (2 * intensity r (p m) m D - Real.log (m : ℝ)) +
      2 * (p m * (((cap r p k m D + 1 : ℕ) : ℝ) - population r p m D))) atTop (𝓝 c) by
    simpa only [mul_zero, add_zero] using hw.add (hd.const_mul 2)).congr ?_
  intro m
  rw [intensity_eq]
  unfold population
  ring

end Regime

end PEqualNP.Outside.L_lib_3363.PinCaps

namespace PEqualNP.Outside.L_lib_3363.PinCaps

open Filter Topology
open PEqualNP.Outside.L_lib_3363.Scale


noncomputable def rate (r : ℕ) (p : ℕ → ℝ) (k : ℝ) (m t : ℕ) : ℝ :=
  (1 - (1 - p m) ^ (1 + min m (cap r p k m t))) ^ r

theorem rate_range {r : ℕ} {p : ℕ → ℝ} {k : ℝ} {m t : ℕ}
    (hp : 0 ≤ p m ∧ p m ≤ 1) : 0 ≤ rate r p k m t ∧ rate r p k m t ≤ 1 := by
  unfold rate
  have h0 : 0 ≤ 1 - p m := sub_nonneg.mpr hp.2
  have h1 : 1 - p m ≤ 1 := by linarith [hp.1]
  exact ⟨pow_nonneg (sub_nonneg.mpr (pow_le_one₀ h0 h1)) _,
    pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ h0 h1)) (sub_le_self _ (pow_nonneg h0 _))⟩

section Regime

variable {r D : ℕ} {p : ℕ → ℝ} {c : ℝ}
    (hr : 0 < r) (hD : 0 < D) (hp : ∀ m, 0 ≤ p m ∧ p m ≤ 1)
    (hw : Tendsto (fun m : ℕ => 2 * intensity r (p m) m D - Real.log (m : ℝ)) atTop (𝓝 c))

include hr hD hp hw in
theorem scaled_rate_bias {t : ℕ} (htD : t < D) (k : ℝ) :
    Tendsto (fun m : ℕ => logSlack m *
      ((m : ℝ) * rate r p k m t / population r p m (t + 1) - 1))
      atTop (𝓝 (if t = 0 then 0 else (r : ℝ) * (k * ((r : ℝ) + 1) ^ t))) := by
  by_cases ht0 : t = 0
  · subst t
    simp only [ite_true]
    apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
    filter_upwards [eventually_base_one hr hD hp hw] with m hm
    have hpop : population r p m 1 = (m : ℝ) * p m ^ r := by
      simp [population, level]
    have hrate : rate r p k m 0 = p m ^ r := by
      simp [rate, cap_zero]
    rw [hrate, hpop, div_self (zero_lt_one.trans_le hm).ne', sub_self, mul_zero]
  have ht : 0 < t := Nat.pos_of_ne_zero ht0
  let K : ℝ := k * ((r : ℝ) + 1) ^ t
  have hLpB : Tendsto (fun m => logSlack m * (p m * population r p m t)) atTop (𝓝 0) := by
    simpa only [intensity_eq, population, logSlack, mul_comm] using prior_intensity hr htD hp hw 2
  have h := rounded_hit_relative K r hp (eventually_population_pos hr hD hp hw t)
    (eventually_p_pos (fun m => (hp m).1) hw) logSlack_top
    (log_div_population hr hD hp hw ht 2) hLpB
  simp only [ite_eq_right ht0]
  apply h.congr'
  filter_upwards [cap_eventually_le_index hr hD hp hw htD.le k,
    eventually_population_pos hr hD hp hw t, eventually_p_pos (fun m => (hp m).1) hw,
    eventually_gt_atTop (0 : ℕ)] with m hcap hB hpm hm
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hbase : 0 < p m * population r p m t := mul_pos hpm hB
  have hrec : (m : ℝ) * (p m * population r p m t) ^ r =
      population r p m (t + 1) := by
    simpa only [intensity_eq, population] using pin_scale r (p m) m t
  rw [rate, min_eq_right hcap, ← hrec, div_pow, Nat.add_comm 1]
  rw [show cap r p k m t = rounded (population r p m t) (logSlack m) K by
    simp [cap, ht0, K]]
  congr 1
  field_simp [hm'.ne', (pow_pos hbase r).ne']

include hr hD hp hw in
theorem cap_step_limit {t : ℕ} (htD : t < D) {σ : ℝ} (hsig : σ = 1 ∨ σ = -1) :
    Tendsto (fun m : ℕ => ∑ u ∈ (Finset.univ : Finset (Fin m)).powerset,
      PEqualNP.Outside.L_lib_3363.PinObservation.mass (rate r p σ m t) m u.card *
      PEqualNP.Outside.L_lib_3363.PinObservation.bad (σ * ((u.card : ℝ) - (cap r p σ m (t + 1) : ℝ)) ≤ 0))
      atTop (𝓝 0) := by
  let B (m : ℕ) := population r p m (t + 1)
  let L := logSlack
  let μ (m : ℕ) := (m : ℝ) * rate r p σ m t
  let n (m : ℕ) := cap r p σ m (t + 1)
  let A := (r : ℝ) + 1
  let d := if t = 0 then 0 else (r : ℝ) * (σ * A ^ t)
  let δ := σ * (σ * A ^ (t + 1) - d)
  have hA : 0 < A := by dsimp [A]; positivity
  have hs : σ * σ = 1 := by rcases hsig with hg|hg <;> norm_num [hg]
  have hδ : 0 < δ := by
    by_cases ht : t = 0
    · simp only [δ, d, ht, zero_add, pow_one, ite_true, sub_zero]
      rw [← mul_assoc, hs, one_mul]
      exact hA
    · have heq : δ = A ^ t := by
        simp only [δ, d, ite_eq_right ht, pow_succ]
        have h : σ * (σ * (A ^ t * A) - (r : ℝ) * (σ * A ^ t)) =
            (σ * σ) * (A ^ t * (A - (r : ℝ))) := by ring
        rw [h, hs, one_mul]
        dsimp only [A]
        ring
      rw [heq]
      exact pow_pos hA _
  have hr_bias := scaled_rate_bias hr hD hp hw htD σ
  have hn_bias := scaled_cap_bias hr hD hp hw (Nat.succ_pos t) σ 0
  have hg : Tendsto (fun m => σ * ((n m : ℝ) - μ m) * (L m / B m)) atTop (𝓝 δ) := by
    refine (show Tendsto (fun m => σ * (
        L m * ((n m : ℝ) / B m - 1) - L m * (μ m / B m - 1))) atTop (𝓝 δ) by
      simpa only [Nat.add_zero, B, L, n, μ, A, d, δ] using (hn_bias.sub hr_bias).const_mul σ).congr ?_
    intro m
    simp only [div_eq_mul_inv]
    ring
  have hLsq : Tendsto (fun m => L m ^ 2 / B m) atTop (𝓝 0) := by
    simpa only [L, B, logSlack, ← pow_mul] using log_div_population hr hD hp hw (Nat.succ_pos t) 4
  refine PEqualNP.Outside.L_lib_3363.PinObservation.mass_cap_limit (B := B) (L := L)
    (fun m u => σ * ((u : ℝ) - (n m : ℝ)) ≤ 0) (by linarith : 0 < δ / 2)
    (fun m => rate_range (hp m)) (eventually_population_pos hr hD hp hw (t + 1))
    (tends_one_of_scaled_tends logSlack_top hr_bias) hLsq ?_
  filter_upwards [hg.eventually_const_lt (show δ / 2 < δ by linarith),
    eventually_population_pos hr hD hp hw (t + 1)] with m hgm hBm
  intro u hu
  have hscale : 0 ≤ L m / B m := div_nonneg (sq_nonneg _) hBm.le
  have hd : 0 ≤ σ * ((u : ℝ) - (n m : ℝ)) * (L m / B m) :=
    mul_nonneg (le_of_lt (lt_of_not_ge hu)) hscale
  have hσ : σ * (((u : ℝ) - μ m) * (L m / B m)) ≤
      |((u : ℝ) - μ m) * (L m / B m)| := by
    rcases hsig with h0|h0
    · simpa only [h0, one_mul] using le_abs_self (((u : ℝ) - μ m) * (L m / B m))
    · simpa only [h0, neg_mul, one_mul] using neg_le_abs (((u : ℝ) - μ m) * (L m / B m))
  calc
    δ / 2 ≤ σ * ((n m : ℝ) - μ m) * (L m / B m) := hgm.le
    _ ≤ σ * (((u : ℝ) - μ m) * (L m / B m)) := by
      nlinarith [show σ * (((u : ℝ) - μ m) * (L m / B m)) =
        σ * ((u : ℝ) - (n m : ℝ)) * (L m / B m) +
          σ * ((n m : ℝ) - μ m) * (L m / B m) by ring]
    _ ≤ _ := hσ

end Regime

end PEqualNP.Outside.L_lib_3363.PinCaps

namespace PEqualNP.Outside.L_lib_3363.Explore


open Finset
open scoped Classical

abbrev Vertex (q m : ℕ) := Fin q × Fin m

variable {q m : ℕ}

noncomputable def firstPin (T : ℕ → Finset (Vertex q m)) (D : ℕ) (x : Vertex q m) :
    ℕ := if he : ∃ k, k ≤ D ∧ x ∈ T k then Nat.find he else D+1

theorem firstPin_le (T : ℕ → Finset (Vertex q m)) (hT : Monotone T) {D k : ℕ} (hk : k ≤ D)
    (x : Vertex q m) : firstPin T D x ≤ k ↔ x ∈ T k := by
  by_cases hex : ∃ j, j ≤ D ∧ x ∈ T j
  · rw [firstPin, dite_eq_left hex]
    exact ⟨fun hfind ↦ hT hfind (Nat.find_spec hex).2, fun hx ↦ Nat.find_min' hex ⟨hk,hx⟩⟩
  · rw [firstPin, dite_eq_right hex]
    exact ⟨fun hle ↦ False.elim (by omega), fun hx ↦ (hex ⟨k,hk,hx⟩).elim⟩

noncomputable def pinKey (T : ℕ → Finset (Vertex q m)) (D : ℕ)
    (x : Vertex q m) : ℕ := firstPin T D x * m + x.2.val

theorem pinKey_lt (T : ℕ → Finset (Vertex q m)) {D : ℕ} {x y : Vertex q m}
    (hxy : firstPin T D x < firstPin T D y) :
    pinKey T D x < pinKey T D y := by
  have hle := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hxy)
  rw [Nat.succ_mul] at hle
  have hx := x.2.isLt
  unfold pinKey
  omega

theorem pinKey_injective_on_color (T : ℕ → Finset (Vertex q m)) (D : ℕ)
    {x y : Vertex q m} (hcol : x.1 = y.1)
    (hkey : pinKey T D x = pinKey T D y) : x = y := by
  have htime : firstPin T D x = firstPin T D y := by
    rcases lt_trichotomy (firstPin T D x) (firstPin T D y) with hlt | heq | hgt
    · exact ((pinKey_lt T hlt).ne hkey).elim
    · exact heq
    · exact ((pinKey_lt T hgt).ne hkey.symm).elim
  apply Prod.ext hcol
  apply Fin.ext
  change firstPin T D x * m + x.2.val = firstPin T D y * m + y.2.val at hkey
  rw [htime] at hkey
  exact Nat.add_left_cancel hkey

theorem pinKey_lt_of_mem (T : ℕ → Finset (Vertex q m)) (hT : Monotone T)
    {D k : ℕ} (hk : k ≤ D) {u v : Vertex q m}
    (hu : u ∈ T k) (hv : v ∉ T k) :
    pinKey T D u < pinKey T D v := by
  apply pinKey_lt T
  have hu' := (firstPin_le T hT hk u).2 hu
  have hv' : ¬ firstPin T D v ≤ k := fun hv' ↦ hv ((firstPin_le T hT hk v).1 hv')
  omega

noncomputable def earlier (T : ℕ → Finset (Vertex q m)) (D : ℕ)
    (x : Vertex q m) : Finset (Vertex q m) :=
  univ.filter (fun y ↦ y.1 = x.1 ∧ pinKey T D y < pinKey T D x)

noncomputable def rank (T : ℕ → Finset (Vertex q m)) (D : ℕ)
    (x : Vertex q m) : ℕ := (earlier T D x).card

def colorCount (T : Finset (Vertex q m)) (j : Fin q) : ℕ :=
  (T.filter (fun y ↦ y.1 = j)).card

theorem rank_lt_colorCount (T : ℕ → Finset (Vertex q m)) (hT : Monotone T)
    {D k : ℕ} (hk : k ≤ D) (x : Vertex q m) :
    rank T D x < colorCount (T k) x.1 ↔ x ∈ T k := by
  by_cases hx : x ∈ T k
  · refine ⟨fun _ ↦ hx, fun _ ↦ ?_⟩
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro y hy
      simp only [earlier, mem_filter, mem_univ, true_and] at hy
      refine mem_filter.mpr ⟨?_, hy.1⟩
      by_contra hnot
      exact (not_lt_of_ge (pinKey_lt_of_mem T hT hk hx hnot).le) hy.2
    · intro heq
      have hx' : x ∈ (T k).filter (fun y ↦ y.1 = x.1) := mem_filter.mpr ⟨hx,rfl⟩
      rw [← heq] at hx'
      simp [earlier] at hx'
  · refine ⟨fun hlt ↦ False.elim ?_, fun hh ↦ (hx hh).elim⟩
    have hsub : (T k).filter (fun y : Vertex q m ↦ y.1 = x.1) ⊆ earlier T D x := by
      intro y hy
      obtain ⟨hy,hcol⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_univ _,hcol,pinKey_lt_of_mem T hT hk hy hx⟩
    exact (not_lt_of_ge (card_le_card hsub)) hlt

theorem rank_lt_m (T : ℕ → Finset (Vertex q m)) (D : ℕ) (x : Vertex q m) :
    rank T D x < m := by
  have hs : earlier T D x ⊂ (({x.1} : Finset (Fin q)) ×ˢ (univ : Finset (Fin m))) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro y hy
      simp only [earlier, mem_filter, mem_univ, true_and] at hy
      exact mem_product.mpr ⟨mem_singleton.mpr hy.1,mem_univ _⟩
    · intro heq
      have hx : x ∈ (({x.1} : Finset (Fin q)) ×ˢ (univ : Finset (Fin m))) := by simp
      rw [← heq] at hx
      simp [earlier] at hx
  simpa [rank] using card_lt_card hs

theorem rank_lt_of_key_lt (T : ℕ → Finset (Vertex q m)) (D : ℕ) {x y : Vertex q m}
    (hcol : x.1 = y.1) (hlt : pinKey T D x < pinKey T D y) :
    rank T D x < rank T D y := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro v hv
    simp only [earlier, mem_filter, mem_univ, true_and] at hv ⊢
    exact ⟨hv.1.trans hcol,hv.2.trans hlt⟩
  · intro heq
    have hx : x ∈ earlier T D y := by simp [earlier,hcol,hlt]
    rw [← heq] at hx
    simp [earlier] at hx

noncomputable def rankEquiv (T : ℕ → Finset (Vertex q m)) (D : ℕ) (j : Fin q) :
    Fin m ≃ Fin m := by
  let index : Fin m → Fin m := fun i ↦ ⟨rank T D (j,i),rank_lt_m T D (j,i)⟩
  have hi : Function.Injective index := by
    intro x y heq
    have hr : rank T D (j,x) = rank T D (j,y) := congrArg Fin.val heq
    rcases lt_trichotomy (pinKey T D (j,x)) (pinKey T D (j,y)) with hlt | hsame | hgt
    · exact ((rank_lt_of_key_lt T D (x := (j,x)) (y := (j,y)) rfl hlt).ne hr).elim
    · exact congrArg Prod.snd (pinKey_injective_on_color T D (x := (j,x)) (y := (j,y)) rfl hsame)
    · exact ((rank_lt_of_key_lt T D (x := (j,y)) (y := (j,x)) rfl hgt).ne hr.symm).elim
  exact Equiv.ofBijective index ⟨hi,Finite.surjective_of_injective hi⟩

@[simp] theorem rankEquiv_val (T : ℕ → Finset (Vertex q m)) (D : ℕ)
    (j : Fin q) (i : Fin m) : (rankEquiv T D j i).val = rank T D (j,i) := rfl

theorem firstPin_congr {T U : ℕ → Finset (Vertex q m)} {D : ℕ}
    (heq : ∀ k ≤ D, T k = U k) (x : Vertex q m) :
    firstPin T D x = firstPin U D x := by
  have hTU : (∃ k, k ≤ D ∧ x ∈ T k) ↔ (∃ k, k ≤ D ∧ x ∈ U k) := by
    constructor
    · rintro ⟨k,hk,hx⟩
      exact ⟨k,hk,heq k hk ▸ hx⟩
    · rintro ⟨k,hk,hx⟩
      exact ⟨k,hk,(heq k hk).symm ▸ hx⟩
  by_cases ht : ∃ k, k ≤ D ∧ x ∈ T k
  · have hu := hTU.mp ht
    simp only [firstPin,dite_eq_left ht,dite_eq_left hu]
    have htp := Nat.find_spec ht
    have hup := Nat.find_spec hu
    exact le_antisymm
      (Nat.find_min' ht ⟨hup.1,(heq _ hup.1).symm ▸ hup.2⟩)
      (Nat.find_min' hu ⟨htp.1,heq _ htp.1 ▸ htp.2⟩)
  · have hu := mt hTU.mpr ht
    simp only [firstPin,dite_eq_right ht,dite_eq_right hu]

theorem pinKey_congr {T U : ℕ → Finset (Vertex q m)} {D : ℕ}
    (heq : ∀ k ≤ D, T k = U k) : pinKey T D = pinKey U D := by
  funext x
  unfold pinKey
  rw [firstPin_congr heq]

theorem rankEquiv_congr {T U : ℕ → Finset (Vertex q m)} {D : ℕ}
    (heq : ∀ k ≤ D, T k = U k) (j : Fin q) : rankEquiv T D j = rankEquiv U D j := by
  ext i : 1
  apply Fin.ext
  simp only [rankEquiv_val, rank, earlier, pinKey_congr heq]

end PEqualNP.Outside.L_lib_3363.Explore

namespace PEqualNP.Outside.L_lib_3363.Explore


open Finset
open scoped Classical

variable {q m : ℕ}

abbrev Anchors (q m : ℕ) := Finset (Vertex q m × Fin q)
abbrev Edges (q m : ℕ) := Finset (Vertex q m × Vertex q m)

def linked (h : Edges q m) (x y : Vertex q m) : Prop :=
  (x,y) ∈ h ∨ (y,x) ∈ h

noncomputable def missing (a : Anchors q m) (h : Edges q m)
    (T : Finset (Vertex q m)) (x : Vertex q m) : Finset (Fin q) :=
  (univ.erase x.1).filter (fun j ↦ (x,j) ∉ a ∧ ¬ ∃ y ∈ T, y.1 = j ∧ linked h x y)

@[simp] theorem mem_missing (a : Anchors q m) (h : Edges q m)
    (T : Finset (Vertex q m)) (x : Vertex q m) (j : Fin q) :
    j ∈ missing a h T x ↔ j ≠ x.1 ∧ (x,j) ∉ a ∧ ¬ ∃ y ∈ T, y.1 = j ∧ linked h x y := by
  simp [missing]

noncomputable def pin (a : Anchors q m) (h : Edges q m) : ℕ → Finset (Vertex q m)
  | 0 => ∅
  | k+1 =>
    let T := pin a h k
    T ∪ univ.filter (fun x ↦ missing a h T x = ∅)

theorem missing_antitone (a : Anchors q m) (h : Edges q m) (x : Vertex q m) :
    Antitone (fun T ↦ missing a h T x) := by
  intro U T hUT j hj
  rw [mem_missing] at hj ⊢
  refine ⟨hj.1, hj.2.1, ?_⟩
  rintro ⟨v, hv, hcolor, hedge⟩
  exact hj.2.2 ⟨v, hUT hv, hcolor, hedge⟩

theorem pin_mono (a : Anchors q m) (h : Edges q m) : Monotone (pin a h) := by
  apply monotone_nat_of_le_succ
  intro k
  exact subset_union_left

theorem mem_pin_succ (a : Anchors q m) (h : Edges q m) (k : ℕ) (x : Vertex q m) :
    x ∈ pin a h (k+1) ↔ missing a h (pin a h k) x = ∅ := by
  induction k with
  | zero =>
    change x ∈ (∅ ∪ univ.filter (fun y ↦ missing a h ∅ y = ∅)) ↔ missing a h ∅ x = ∅
    rw [empty_union]
    exact ⟨fun hx ↦ (mem_filter.mp hx).2, fun hx ↦ mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  | succ k ih =>
    change x ∈ (pin a h (k+1) ∪ univ.filter (fun y ↦ missing a h (pin a h (k+1)) y = ∅)) ↔
      missing a h (pin a h (k+1)) x = ∅
    simp only [mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro (hx | hx)
      · have hle := missing_antitone a h x
          (pin_mono a h (show k ≤ k + 1 by omega))
        change missing a h (pin a h (k+1)) x ⊆ missing a h (pin a h k) x at hle
        rw [ih.mp hx, subset_empty] at hle
        exact hle
      · exact hx
    · exact Or.inr

noncomputable def mark (h : Edges q m) (order : Vertex q m → ℕ)
    (x : Vertex q m) (j : Fin q) (i : ℕ) : Prop :=
  ∃ y : Vertex q m, y.1 = j ∧ order y = i ∧ linked h x y

noncomputable def thresholdMissing (a : Anchors q m)
    (marks : Vertex q m → Fin q → ℕ → Prop) (bounds : Fin q → ℕ)
    (x : Vertex q m) : Finset (Fin q) :=
  (univ.erase x.1).filter (fun j ↦ (x,j) ∉ a ∧ ¬ ∃ i < bounds j, marks x j i)

@[simp] theorem mem_thresholdMissing (a : Anchors q m)
    (marks : Vertex q m → Fin q → ℕ → Prop) (bounds : Fin q → ℕ) (x : Vertex q m) (j : Fin q) :
    j ∈ thresholdMissing a marks bounds x ↔
      j ≠ x.1 ∧ (x,j) ∉ a ∧ ¬ ∃ i < bounds j, marks x j i := by
  simp [thresholdMissing]

theorem missing_eq_threshold (a : Anchors q m) (h : Edges q m)
    {D k : ℕ} (hk : k ≤ D) (x : Vertex q m) :
    missing a h (pin a h k) x =
      thresholdMissing a (mark h (rank (pin a h) D)) (colorCount (pin a h k)) x := by
  ext j
  simp only [mem_missing, mem_thresholdMissing, mark]
  refine and_congr_right (fun _ ↦ and_congr_right (fun _ ↦ not_congr ?_))
  constructor
  · rintro ⟨y, hy, rfl, hlink⟩
    exact ⟨rank (pin a h) D y, (rank_lt_colorCount (pin a h) (pin_mono a h) hk y).2 hy, y, rfl, rfl, hlink⟩
  · rintro ⟨_, hlt, y, rfl, rfl, hlink⟩
    exact ⟨y, (rank_lt_colorCount (pin a h) (pin_mono a h) hk y).1 hlt, rfl, hlink⟩

noncomputable def activate (a : Anchors q m)
    (marks : Vertex q m → Fin q → ℕ → Prop) (bounds : Fin q → ℕ) : Finset (Vertex q m) :=
  univ.filter (fun x ↦ thresholdMissing a marks bounds x = ∅)

theorem pin_succ_eq_activation (a : Anchors q m) (h : Edges q m) {D k : ℕ} (hk : k ≤ D) :
    pin a h (k+1) = activate a (mark h (rank (pin a h) D)) (colorCount (pin a h k)) := by
  ext x
  simp [activate, mem_pin_succ, missing_eq_threshold a h hk x]

theorem thresholdMissing_antitone (a : Anchors q m)
    (marks : Vertex q m → Fin q → ℕ → Prop) (x : Vertex q m) :
    Antitone (fun bounds ↦ thresholdMissing a marks bounds x) := by
  intro lo hi hle j hj
  simp only [thresholdMissing, mem_filter] at hj ⊢
  refine ⟨hj.1,hj.2.1,?_⟩
  rintro ⟨i, hi, hmark⟩
  exact hj.2.2 ⟨i, lt_of_lt_of_le hi (hle j),hmark⟩

theorem activate_mono (a : Anchors q m) (marks : Vertex q m → Fin q → ℕ → Prop) :
    Monotone (activate a marks) := by
  intro lo hi hle x hx
  simp only [activate, mem_filter, mem_univ, true_and] at hx ⊢
  have hsub := thresholdMissing_antitone a marks x hle
  change thresholdMissing a marks hi x ⊆ thresholdMissing a marks lo x at hsub
  rwa [hx, subset_empty] at hsub

theorem colorCount_mono {T U : Finset (Vertex q m)} (htu : T ⊆ U) :
    colorCount T ≤ colorCount U := by
  intro j
  exact card_le_card (filter_subset_filter _ htu)

theorem bounds_step (a : Anchors q m) (h : Edges q m) {D k : ℕ} (hk : k ≤ D)
    {lo hi : Fin q → ℕ} (hl : lo ≤ colorCount (pin a h k)) (hh : colorCount (pin a h k) ≤ hi) :
    colorCount (activate a (mark h (rank (pin a h) D)) lo) ≤ colorCount (pin a h (k+1)) ∧
      colorCount (pin a h (k+1)) ≤ colorCount (activate a (mark h (rank (pin a h) D)) hi) := by
  rw [pin_succ_eq_activation a h hk]
  exact ⟨colorCount_mono (activate_mono _ _ hl), colorCount_mono (activate_mono _ _ hh)⟩

def before (a : Anchors q m) (h : Edges q m) (D : ℕ) (u v : Vertex q m) : Prop :=
  pinKey (pin a h) D u < pinKey (pin a h) D v ∨
    (pinKey (pin a h) D u = pinKey (pin a h) D v ∧ u.1 < v.1)

noncomputable def ghostMark (a : Anchors q m) (h ghost : Edges q m) (D : ℕ)
    (x : Vertex q m) (j : Fin q) (i : ℕ) : Prop :=
  ∃ y : Vertex q m, y.1 = j ∧ rank (pin a h) D y = i ∧
    (if before a h D y x then linked h x y else linked ghost x y)

private theorem missing_eq_ghost_not_mem (a : Anchors q m) (h ghost : Edges q m)
    {D k : ℕ} (hk : k ≤ D) {x : Vertex q m} (hx : x ∉ pin a h k) :
    missing a h (pin a h k) x =
      thresholdMissing a (ghostMark a h ghost D) (colorCount (pin a h k)) x := by
  ext j
  simp only [mem_missing, mem_thresholdMissing, ghostMark]
  refine and_congr_right (fun _ ↦ and_congr_right (fun _ ↦ not_congr ?_))
  constructor
  · rintro ⟨y,hy,rfl,he⟩
    have hb : before a h D y x := .inl (pinKey_lt_of_mem (pin a h) (pin_mono a h) hk hy hx)
    exact ⟨rank (pin a h) D y,(rank_lt_colorCount (pin a h) (pin_mono a h) hk y).2 hy,y,rfl,rfl,by rwa [ite_eq_left hb]⟩
  · rintro ⟨_,hlt,y,rfl,rfl,he⟩
    have hy := (rank_lt_colorCount (pin a h) (pin_mono a h) hk y).1 hlt
    have hb : before a h D y x := .inl (pinKey_lt_of_mem (pin a h) (pin_mono a h) hk hy hx)
    exact ⟨y,hy,rfl,by rwa [ite_eq_left hb] at he⟩

theorem missing_eq_ghost (a : Anchors q m) (h ghost : Edges q m) {D k : ℕ} (hk : k ≤ D)
    (x : Vertex q m) :
    missing a h (pin a h k) x =
      thresholdMissing a (ghostMark a h ghost D) (colorCount (pin a h k)) x := by
  induction k with
  | zero => exact missing_eq_ghost_not_mem a h ghost hk (by simp [pin])
  | succ k ih =>
    by_cases hx : x ∈ pin a h (k+1)
    · have hprev := (mem_pin_succ a h k x).1 hx
      have hsmall := Nat.le_succ k
      have hspace := pin_mono a h hsmall
      have hleft := missing_antitone a h x hspace
      change missing a h (pin a h (k+1)) x ⊆ missing a h (pin a h k) x at hleft
      rw [hprev, subset_empty] at hleft
      have hprev' : thresholdMissing a (ghostMark a h ghost D) (colorCount (pin a h k)) x = ∅ :=
        (ih (hsmall.trans hk)).symm.trans hprev
      have hright := thresholdMissing_antitone a (ghostMark a h ghost D) x
        (colorCount_mono hspace)
      change thresholdMissing a (ghostMark a h ghost D) (colorCount (pin a h (k+1))) x ⊆
        thresholdMissing a (ghostMark a h ghost D) (colorCount (pin a h k)) x at hright
      rw [hprev', subset_empty] at hright
      exact hleft.trans hright.symm
    · exact missing_eq_ghost_not_mem a h ghost hk hx

noncomputable def trace (a : Anchors q m) (marks : Vertex q m → Fin q → ℕ → Prop) :
    ℕ → Finset (Vertex q m)
  | 0 => ∅
  | k+1 => activate a marks (colorCount (trace a marks k))

theorem pin_eq_ghost_trace (a : Anchors q m) (h ghost : Edges q m) {D k : ℕ} (hk : k ≤ D+1) :
    pin a h k = trace a (ghostMark a h ghost D) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k ≤ D := by omega
    rw [trace, ← ih (by omega)]
    ext x
    simp [activate, mem_pin_succ, missing_eq_ghost a h ghost hk' x]

end PEqualNP.Outside.L_lib_3363.Explore

namespace PEqualNP.Outside.L_lib_3363.CouplingRoute


open scoped BigOperators

abbrev Vertex (q m : ℕ) := Fin q × Fin m

abbrev Pair (q m : ℕ) := {e : Vertex q m × Vertex q m // e.1.1 < e.2.1}

abbrev Slot (q m : ℕ) := {s : Vertex q m × Vertex q m // s.1.1 ≠ s.2.1}

variable {q m : ℕ}

def normalize : Slot q m ≃ Pair q m × Bool where
  toFun s :=
    if h : s.val.1.1 < s.val.2.1 then (⟨s.val, h⟩, true)
    else (⟨s.val.swap, lt_of_le_of_ne (le_of_not_gt h) s.property.symm⟩, false)
  invFun e :=
    if e.2 then ⟨e.1.val, e.1.property.ne⟩
    else ⟨e.1.val.swap, e.1.property.ne.symm⟩
  left_inv s := by
    by_cases h : s.val.1.1 < s.val.2.1 <;> simp [h]
  right_inv e := by
    rcases e with ⟨e, b⟩
    cases b <;> simp [e.property, e.property.not_gt]

def relabelSender (sender : Vertex q m ≃ Vertex q m)
    (hcolor : ∀ x, (sender x).1 = x.1) : Slot q m ≃ Slot q m :=
  Equiv.subtypeEquiv (Equiv.prodCongr (Equiv.refl _) sender) (by
    intro x
    simp [hcolor])

def flipPair (flip : Pair q m → Bool) : Pair q m × Bool ≃ Pair q m × Bool where
  toFun e := (e.1, if flip e.1 then !e.2 else e.2)
  invFun e := (e.1, if flip e.1 then !e.2 else e.2)
  left_inv e := by
    rcases e with ⟨e,b⟩
    cases b <;> cases h : flip e <;> simp [h]
  right_inv e := by
    rcases e with ⟨e,b⟩
    cases b <;> cases h : flip e <;> simp [h]

def route (sender : Vertex q m ≃ Vertex q m)
    (hcolor : ∀ x, (sender x).1 = x.1) (key : Vertex q m → ℕ) :
    Slot q m ≃ Pair q m × Bool :=
  (relabelSender sender hcolor).trans
    (normalize.trans (flipPair fun e ↦ decide (key e.val.2 < key e.val.1)))

theorem route_real_of_earlier (sender : Vertex q m ≃ Vertex q m)
    (hcolor : ∀ x, (sender x).1 = x.1) (key : Vertex q m → ℕ)
    (s : Slot q m) (hearly : key (sender s.val.2) < key s.val.1) :
    route sender hcolor key s = ((normalize (relabelSender sender hcolor s)).1, false) := by
  change flipPair (fun e ↦ decide (key e.val.2 < key e.val.1))
    (normalize (relabelSender sender hcolor s)) = _
  have hrel : (relabelSender sender hcolor s).val = (s.val.1, sender s.val.2) := rfl
  by_cases hlt : s.val.1.1 < (sender s.val.2).1
  · simp [normalize, flipPair, hlt, hrel, hearly]
  · simp [normalize, flipPair, hlt, hrel, hearly.not_gt]

section Weight

variable {α β Trace : Type*} [Fintype α] [Fintype β]

def adaptiveEquiv (route : Trace → β ≃ α) (inTrace : (α → Bool) → Trace)
    (outTrace : (β → Bool) → Trace)
    (leftTrace : ∀ b, outTrace (b ∘ route (inTrace b)) = inTrace b)
    (rightTrace : ∀ f, inTrace (f ∘ (route (outTrace f)).symm) = outTrace f) :
    (α → Bool) ≃ (β → Bool) where
  toFun b := b ∘ route (inTrace b)
  invFun f := f ∘ (route (outTrace f)).symm
  left_inv b := by
    funext i
    change b (route (inTrace b) ((route (outTrace (b ∘ route (inTrace b)))).symm i)) = b i
    rw [leftTrace b, Equiv.apply_symm_apply]
  right_inv f := by
    funext i
    change f ((route (outTrace f)).symm (route (inTrace (f ∘ (route (outTrace f)).symm)) i)) = f i
    rw [rightTrace f, Equiv.symm_apply_apply]

noncomputable def mass {ι : Type*} [Fintype ι] (p : ℝ) (bits : ι → Bool) : ℝ :=
  ∏ i, if bits i then p else 1 - p

theorem mass_reindex (p : ℝ) (r : β ≃ α) (bits : α → Bool) :
    mass p (bits ∘ r) = mass p bits := by
  exact r.prod_comp (fun i ↦ if bits i then p else 1 - p)

theorem total_mass {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    ∑ bits : ι → Bool, mass p bits = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun (_ : ι) (b : Bool) ↦ if b then p else 1 - p)]
  simp

variable [DecidableEq α] [DecidableEq β]

theorem adaptive_sum (route : Trace → β ≃ α) (inTrace : (α → Bool) → Trace)
    (outTrace : (β → Bool) → Trace)
    (leftTrace : ∀ b, outTrace (b ∘ route (inTrace b)) = inTrace b)
    (rightTrace : ∀ f, inTrace (f ∘ (route (outTrace f)).symm) = outTrace f)
    (p : ℝ) (F : (α → Bool) → ℝ) (G : (β → Bool) → ℝ)
    (hfg : ∀ b, F b = G (b ∘ route (inTrace b))) :
    ∑ b, mass p b * F b = ∑ f, mass p f * G f := by
  classical
  let e := adaptiveEquiv route inTrace outTrace leftTrace rightTrace
  apply Fintype.sum_equiv e
  intro b
  change mass p b * F b = mass p (b ∘ route (inTrace b)) * G (b ∘ route (inTrace b))
  rw [mass_reindex, hfg]

end Weight

end PEqualNP.Outside.L_lib_3363.CouplingRoute

namespace PEqualNP.Outside.L_lib_3363.ConcreteCoupling


open Finset
open scoped Classical BigOperators
open PEqualNP.Outside.L_lib_3363.Explore
open PEqualNP.Outside.L_lib_3363.CouplingRoute (Pair Slot normalize relabelSender route
  route_real_of_earlier adaptive_sum mass)

variable {q m : ℕ}

abbrev GraphBits (q m : ℕ) := (Pair q m × Bool) → Bool
abbrev MarkBits (q m : ℕ) := Slot q m → Bool
abbrev Order (q m : ℕ) := (Fin q → (Fin m ≃ Fin m)) × (Vertex q m → ℕ)

noncomputable def graph (b : GraphBits q m) : Edges q m :=
  univ.filter (fun e ↦ ∃ h : e.1.1 < e.2.1, b (⟨e,h⟩,false) = true)

noncomputable def marks (f : MarkBits q m) (x : Vertex q m) (j : Fin q) (i : ℕ) : Prop :=
  ∃ hc : x.1 ≠ j, ∃ hi : i < m, f ⟨(x,(j,⟨i,hi⟩)),hc⟩ = true

theorem linked_iff_bit (b : GraphBits q m) (x y : Vertex q m) (hc : x.1 ≠ y.1) :
    linked (graph b) x y ↔ b ((normalize ⟨(x,y),hc⟩).1,false) = true := by
  by_cases hl : x.1 < y.1
  · simp [linked, graph, CouplingRoute.normalize, hl, hl.not_gt]
  · have hg : y.1 < x.1 := lt_of_le_of_ne (le_of_not_gt hl) hc.symm
    simp [linked, graph, CouplingRoute.normalize, hl, hg]

noncomputable def orderOf (T : ℕ → Finset (Vertex q m)) (D : ℕ) : Order q m :=
  (rankEquiv T D, pinKey T D)

def sender (O : Order q m) : Vertex q m ≃ Vertex q m where
  toFun x := (x.1, (O.1 x.1).symm x.2)
  invFun x := (x.1, O.1 x.1 x.2)
  left_inv x := by simp
  right_inv x := by simp

def reroute (O : Order q m) : Slot q m ≃ (Pair q m × Bool) :=
  route (sender O) (fun _ ↦ rfl) O.2

theorem rank_slot (T : ℕ → Finset (Vertex q m)) (D : ℕ) (y : Vertex q m) :
    sender (orderOf T D) (y.1, ⟨rank T D y,rank_lt_m T D y⟩) = y := by
  obtain ⟨j,i⟩ := y
  change (j,(rankEquiv T D j).symm (rankEquiv T D j i)) = (j,i)
  simp

theorem rank_sender (T : ℕ → Finset (Vertex q m)) (D : ℕ) (j : Fin q) (i : Fin m) :
    rank T D (sender (orderOf T D) (j,i)) = i.val := by
  change (rankEquiv T D j ((rankEquiv T D j).symm i)).val = i.val
  rw [Equiv.apply_symm_apply]

theorem reroute_real (b : GraphBits q m) (T : ℕ → Finset (Vertex q m)) (D : ℕ)
    (x : Vertex q m) (j : Fin q) (hc : x.1 ≠ j) (i : Fin m)
    (hk : pinKey T D (sender (orderOf T D) (j,i)) < pinKey T D x) :
    (b ∘ reroute (orderOf T D)) ⟨(x,(j,i)),hc⟩ = true ↔
      linked (graph b) x (sender (orderOf T D) (j,i)) := by
  let z : Slot q m := ⟨(x,(j,i)),hc⟩
  have hr := route_real_of_earlier (sender (orderOf T D)) (fun _ ↦ rfl)
    (pinKey T D) z hk
  change b (route (sender (orderOf T D)) (fun _ ↦ rfl) (pinKey T D) z) = true ↔ _
  rw [hr]
  exact (linked_iff_bit b _ _ hc).symm

theorem missing_when_unpinned (a : Anchors q m) (b : GraphBits q m)
    (T : ℕ → Finset (Vertex q m)) (hT : Monotone T) {D k : ℕ} (hk : k ≤ D)
    (x : Vertex q m) (hx : x ∉ T k) :
    missing a (graph b) (T k) x =
      thresholdMissing a (marks (b ∘ reroute (orderOf T D))) (colorCount (T k)) x := by
  ext j
  simp only [mem_missing,mem_thresholdMissing,marks]
  refine and_congr_right (fun hc ↦ and_congr_right (fun _ ↦ not_congr ?_))
  constructor
  · rintro ⟨y,hy,rfl,hl⟩
    let i : Fin m := ⟨rank T D y,rank_lt_m T D y⟩
    refine ⟨i.val,(rank_lt_colorCount T hT hk y).2 hy,hc.symm,i.isLt,?_⟩
    have hs : sender (orderOf T D) (y.1,i) = y := rank_slot T D y
    have hearly : pinKey T D (sender (orderOf T D) (y.1,i)) < pinKey T D x := by
      rw [hs]
      exact pinKey_lt_of_mem T hT hk hy hx
    exact (reroute_real b T D x y.1 hc.symm i hearly).2 (by rwa [hs])
  · rintro ⟨i,hi,he,hm,hb⟩
    let y := sender (orderOf T D) (j,⟨i,hm⟩)
    have hycolor : y.1 = j := rfl
    have hy : y ∈ T k := (rank_lt_colorCount T hT hk y).1 (by
      rw [rank_sender,hycolor]
      exact hi)
    exact ⟨y,hy,hycolor,(reroute_real b T D x j he ⟨i,hm⟩
      (pinKey_lt_of_mem T hT hk hy hx)).1 hb⟩

theorem trace_mono (a : Anchors q m) (F : Vertex q m → Fin q → ℕ → Prop) :
    Monotone (trace a F) := by
  refine monotone_nat_of_le_succ ?_
  intro k
  induction k with
  | zero => exact empty_subset _
  | succ k ih =>
    exact activate_mono a F (colorCount_mono ih)

theorem mem_trace_succ (a : Anchors q m) (F : Vertex q m → Fin q → ℕ → Prop)
    (k : ℕ) (x : Vertex q m) :
    x ∈ trace a F (k+1) ↔ thresholdMissing a F (colorCount (trace a F k)) x = ∅ := by
  change x ∈ univ.filter (fun x ↦ thresholdMissing a F (colorCount (trace a F k)) x = ∅) ↔ _
  exact ⟨fun hx ↦ (mem_filter.mp hx).2,fun hx ↦ mem_filter.mpr ⟨mem_univ _,hx⟩⟩

theorem missing_agrees (a : Anchors q m) (b : GraphBits q m)
    (T : ℕ → Finset (Vertex q m)) (hT : Monotone T) (D : ℕ)
    (f : MarkBits q m) (hf : f = b ∘ reroute (orderOf T D))
    {k : ℕ} (hk : k ≤ D)
    (hPin : pin a (graph b) k = T k) (hTrace : trace a (marks f) k = T k)
    (x : Vertex q m) :
    missing a (graph b) (pin a (graph b) k) x =
      thresholdMissing a (marks f) (colorCount (trace a (marks f) k)) x := by
  by_cases hx : x ∈ T k
  · cases k with
    | zero =>
      rw [← hPin] at hx
      simp [pin] at hx
    | succ k =>
      have h1 := (mem_pin_succ a (graph b) k x).1 (hPin.symm ▸ hx)
      have h2 := (mem_trace_succ a (marks f) k x).1 (hTrace.symm ▸ hx)
      have hs1 := missing_antitone a (graph b) x (pin_mono a (graph b) (Nat.le_succ k))
      have hs2 := thresholdMissing_antitone a (marks f) x
        (colorCount_mono (trace_mono a (marks f) (Nat.le_succ k)))
      change missing a (graph b) (pin a (graph b) (k+1)) x ⊆
        missing a (graph b) (pin a (graph b) k) x at hs1
      change thresholdMissing a (marks f) (colorCount (trace a (marks f) (k+1))) x ⊆
        thresholdMissing a (marks f) (colorCount (trace a (marks f) k)) x at hs2
      rw [h1,subset_empty] at hs1
      rw [h2,subset_empty] at hs2
      exact hs1.trans hs2.symm
  · rw [hPin,hTrace,hf]
    exact missing_when_unpinned a b T hT hk x hx

theorem traces_agree (a : Anchors q m) (b : GraphBits q m)
    (T : ℕ → Finset (Vertex q m)) (hT : Monotone T) (D : ℕ)
    (f : MarkBits q m) (hf : f = b ∘ reroute (orderOf T D))
    (hside : T = pin a (graph b) ∨ T = trace a (marks f)) :
    ∀ k ≤ D+1, pin a (graph b) k = trace a (marks f) k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hk' : k ≤ D := by omega
    have he := ih (by omega)
    have hs : pin a (graph b) k = T k ∧ trace a (marks f) k = T k := by
      rcases hside with h | h
      · rw [h,he]
        exact ⟨rfl,rfl⟩
      · rw [h,he]
        exact ⟨rfl,rfl⟩
    ext x
    rw [mem_pin_succ,mem_trace_succ,missing_agrees a b T hT D f hf hk' hs.1 hs.2 x]

theorem orderOf_congr {T U : ℕ → Finset (Vertex q m)} {D : ℕ}
    (he : ∀ k ≤ D,T k = U k) : orderOf T D = orderOf U D :=
  Prod.ext (funext fun j ↦ rankEquiv_congr he j) (pinKey_congr he)

theorem forward_order (a : Anchors q m) (D : ℕ) (b : GraphBits q m) :
    orderOf (trace a (marks (b ∘ reroute (orderOf (pin a (graph b)) D)))) D =
      orderOf (pin a (graph b)) D := by
  apply orderOf_congr
  intro k hk
  exact (traces_agree a b _ (pin_mono a _) D _ rfl (.inl rfl) k (by omega)).symm

theorem inverse_order (a : Anchors q m) (D : ℕ) (f : MarkBits q m) :
    orderOf (pin a (graph (f ∘ (reroute (orderOf (trace a (marks f)) D)).symm))) D =
      orderOf (trace a (marks f)) D := by
  let T := trace a (marks f)
  let b := f ∘ (reroute (orderOf T D)).symm
  have hf : f = b ∘ reroute (orderOf T D) := by
    funext z
    simp [b,Function.comp_def]
  apply orderOf_congr
  intro k hk
  exact traces_agree a b T (trace_mono a _) D f hf (.inr rfl) k (by omega)

theorem observation_sum (a : Anchors q m) (D : ℕ) (p : ℝ)
    (F : (Vertex q m → Finset (Fin q)) → ℝ) :
    (∑ b : GraphBits q m, mass p b * F (missing a (graph b) (pin a (graph b) D))) =
      ∑ f : MarkBits q m, mass p f *
        F (thresholdMissing a (marks f) (colorCount (trace a (marks f) D))) := by
  apply adaptive_sum reroute (fun b ↦ orderOf (pin a (graph b)) D)
    (fun f ↦ orderOf (trace a (marks f)) D) (forward_order a D) (inverse_order a D)
  intro b
  congr 1
  funext x
  let T := pin a (graph b)
  let f := b ∘ reroute (orderOf T D)
  have he := traces_agree a b T (pin_mono a _) D f rfl (.inl rfl) D (by omega)
  exact missing_agrees a b T (pin_mono a _) D f rfl le_rfl rfl he.symm x

end PEqualNP.Outside.L_lib_3363.ConcreteCoupling

namespace PEqualNP.Outside.L_lib_3363.ProductLaw


open scoped BigOperators Classical
open Finset

theorem split_bit_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (weight : (i : ι) → κ i → Bool → ℝ) (F : (∀ i, κ i → Bool) → ℝ) :
    (∑ b : Sigma κ → Bool,
        (∏ s : Sigma κ, weight s.1 s.2 (b s)) * F (fun i j ↦ b ⟨i, j⟩)) =
      ∑ b : (∀ i, κ i → Bool), (∏ i, ∏ j, weight i j (b i j)) * F b := by
  apply Fintype.sum_equiv (Equiv.piCurry (fun (_ : ι) (_ : κ _) ↦ Bool))
  intro b
  change (∏ s : Sigma κ, weight s.1 s.2 (b s)) * F (fun i j ↦ b ⟨i, j⟩) =
    (∏ i, ∏ j, weight i j (b ⟨i, j⟩)) * F (fun i j ↦ b ⟨i, j⟩)
  rw [Fintype.prod_sigma]

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

theorem product_event (μ : ∀ i, Ω i → ℝ) (event : ∀ i, Ω i → Prop)
    [∀ i, DecidablePred (event i)] :
    (∑ ω : (∀ i, Ω i), if ∀ i, event i (ω i) then ∏ i, μ i (ω i) else 0) =
      ∏ i, ∑ w : Ω i, if event i w then μ i w else 0 := by
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun ω _ ↦ ?_
  exact Fintype.prod_ite_zero.symm

theorem coordinate_expectation (μ : ∀ i, Ω i → ℝ) (htotal : ∀ i, ∑ w, μ i w = 1)
    (k : ι) (F : Ω k → ℝ) :
    (∑ ω : (∀ i, Ω i), (∏ i, μ i (ω i)) * F (ω k)) = ∑ w, μ k w * F w := by
  let ν (i : ι) (w : Ω i) := μ i w * (if h : i = k then F (h ▸ w) else 1)
  calc
    _ = ∑ ω : (∀ i, Ω i), ∏ i, ν i (ω i) := by
      refine sum_congr rfl fun ω _ ↦ ?_
      simp only [ν, prod_mul_distrib]
      congr 1
      rw [prod_eq_single k]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    _ = ∏ i, ∑ w, ν i w := (Fintype.prod_sum ν).symm
    _ = _ := by
      rw [prod_eq_single k]
      · simp [ν]
      · intro i _ hi
        simp [ν, hi, htotal i]
      · simp

private theorem coordinate_mass {A : Type*} [Fintype A] (μ : A → ℝ)
    (event : A → Bool) (p : ℝ) (htotal : ∑ w, μ w = 1)
    (htrue : (∑ w, if event w then μ w else 0) = p) (b : Bool) :
    (∑ w, if event w = b then μ w else 0) = (if b then p else 1 - p) := by
  cases b with
  | true => simpa using htrue
  | false =>
    have hsplit :
        (∑ w, if event w = false then μ w else 0) +
          (∑ w, if event w then μ w else 0) = ∑ w, μ w := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun w _ ↦ ?_
      cases event w <;> simp
    rw [htrue, htotal] at hsplit
    simpa using (eq_sub_of_add_eq hsplit)

theorem receiver_mask_law (μ : ∀ i, Ω i → ℝ) (event : ∀ i, Ω i → Bool)
    (p : ι → ℝ) (htotal : ∀ i, ∑ w, μ i w = 1)
    (htrue : ∀ i, (∑ w, if event i w then μ i w else 0) = p i)
    (F : (ι → Bool) → ℝ) :
    (∑ ω : (∀ i, Ω i), (∏ i, μ i (ω i)) * F (fun i ↦ event i (ω i))) =
      ∑ b : ι → Bool, (∏ i, if b i then p i else 1 - p i) * F b := by
  let e (ω : ∀ i, Ω i) : ι → Bool := fun i ↦ event i (ω i)
  calc
    (∑ ω, (∏ i, μ i (ω i)) * F (e ω)) =
        ∑ ω, ∑ b : ι → Bool, if e ω = b then (∏ i, μ i (ω i)) * F b else 0 := by
      refine sum_congr rfl fun ω _ ↦ ?_
      rw [sum_eq_single (e ω)]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    _ = ∑ b : ι → Bool, ∑ ω, if e ω = b then (∏ i, μ i (ω i)) * F b else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun b _ ↦ ?_
      have htest (ω : ∀ i, Ω i) : e ω = b ↔ ∀ i, event i (ω i) = b i :=
        ⟨fun h i ↦ congrFun h i, funext⟩
      have hfactor (ω : ∀ i, Ω i) :
          (if e ω = b then (∏ i, μ i (ω i)) * F b else 0) =
            (if ∀ i, event i (ω i) = b i then ∏ i, μ i (ω i) else 0) * F b := by
        by_cases h : e ω = b
        · simp [h, (htest ω).mp h]
        · have hn : ¬ ∀ i, event i (ω i) = b i := (not_congr (htest ω)).mp h
          simp [h, hn]
      simp only [hfactor, ← sum_mul]
      rw [product_event μ (fun i w ↦ event i w = b i)]
      congr 1
      refine prod_congr rfl fun i _ ↦ ?_
      exact coordinate_mass (μ i) (event i) (p i) (htotal i) (htrue i) (b i)

end Product

section Masks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def trueSet (bits : ι → Bool) : Finset ι := univ.filter (fun i ↦ bits i = true)

def trueSetEquiv : (ι → Bool) ≃ Finset ι where
  toFun := trueSet
  invFun s i := decide (i ∈ s)
  left_inv bits := by
    funext i
    cases h : bits i <;> simp [trueSet, h]
  right_inv s := by
    ext i
    simp [trueSet]

omit [DecidableEq ι] in
theorem mask_weight (p : ℝ) (bits : ι → Bool) :
    (∏ i, if bits i then p else 1 - p) =
      p ^ (trueSet bits).card * (1 - p) ^ (Fintype.card ι - (trueSet bits).card) := by
  rw [prod_ite, prod_const, prod_const]
  have hcard := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i ↦ bits i = true)
  simp only [card_univ] at hcard
  unfold trueSet
  congr 2
  omega

theorem mask_support_law (p : ℝ) (F : Finset ι → ℝ) :
    (∑ b : ι → Bool, (∏ i, if b i then p else 1 - p) * F (trueSet b)) =
      ∑ s ∈ (univ : Finset ι).powerset,
        p ^ s.card * (1 - p) ^ (Fintype.card ι - s.card) * F s := by
  rw [powerset_univ]
  exact Fintype.sum_equiv (trueSetEquiv (ι := ι)) _ _ fun b ↦ by
    change (∏ i, if b i then p else 1 - p) * F (trueSet b) =
      p ^ (trueSet b).card * (1 - p) ^ (Fintype.card ι - (trueSet b).card) * F (trueSet b)
    rw [mask_weight]

theorem false_on_mass (p : ℝ) (s : Finset ι) :
    (∑ b : ι → Bool,
      if ∀ i ∈ s, b i = false then (∏ i, if b i then p else 1 - p) else 0) =
      (1 - p) ^ s.card := by
  trans ∏ i, ∑ b : Bool, if i ∈ s → b = false then (if b then p else 1 - p) else 0
  · exact product_event (Ω := fun _ : ι ↦ Bool) (fun _ b ↦ if b then p else 1 - p)
      (fun i b ↦ i ∈ s → b = false)
  have hx (i : ι) : (∑ b : Bool,
      if i ∈ s → b = false then (if b then p else 1 - p) else 0) =
        (if i ∈ s then 1 - p else 1) := by
    by_cases hi : i ∈ s <;> simp [hi]
  simp_rw [hx]
  rw [prod_ite, prod_const, prod_const, one_pow, mul_one]
  simp

end Masks

theorem binomial_to_powerset {α : Type*} (s : Finset α) (p : ℝ) (F : ℕ → ℝ) :
    (∑ k ∈ range (s.card + 1), (s.card.choose k : ℝ) * (p^k * (1-p)^(s.card-k) * F k)) =
      ∑ t ∈ s.powerset, p^t.card * (1-p)^(s.card-t.card) * F t.card := by
  rw [sum_powerset_apply_card (fun k ↦ p^k * (1-p)^(s.card-k) * F k)]
  simp only [nsmul_eq_mul]

def markPrefix (m n : ℕ) : Finset (Option (Fin m)) :=
  insert none ((univ.filter fun i : Fin m ↦ i.val < n).map ⟨some, Option.some_injective _⟩)

theorem markPrefix_card (m n : ℕ) : (markPrefix m n).card = 1 + min m n := by
  have hnone : none ∉ (univ.filter fun i : Fin m ↦ i.val < n).map
      ⟨some, Option.some_injective _⟩ := by simp
  rw [markPrefix, card_insert_of_notMem hnone, card_map, Fin.card_filter_val_lt, Nat.add_comm]

theorem markPrefix_false_iff {m n : ℕ} (bits : Option (Fin m) → Bool) :
    (∀ i ∈ markPrefix m n, bits i = false) ↔
      bits none = false ∧ ∀ i : Fin m, i.val < n → bits (some i) = false := by
  constructor
  · intro h
    refine ⟨h none (by simp [markPrefix]), fun i hi ↦ h (some i) ?_⟩
    simp [markPrefix, hi]
  · rintro ⟨hnone, hsome⟩ i hi
    cases i with
    | none => exact hnone
    | some i => exact hsome i (by simpa [markPrefix] using hi)

theorem markPrefix_false_mass (p : ℝ) (m n : ℕ) :
    (∑ b : Option (Fin m) → Bool,
      if ∀ i ∈ markPrefix m n, b i = false then (∏ i, if b i then p else 1 - p) else 0) =
        (1 - p) ^ (1 + min m n) := by
  rw [false_on_mass, markPrefix_card]

section Count

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

theorem receiver_count_law (μ : ∀ i, Ω i → ℝ) (event : ∀ i, Ω i → Bool)
    (p : ℝ) (htotal : ∀ i, ∑ w, μ i w = 1)
    (htrue : ∀ i, (∑ w, if event i w then μ i w else 0) = p) (F : ℕ → ℝ) :
    (∑ ω : (∀ i, Ω i), (∏ i, μ i (ω i)) * F (trueSet (fun i ↦ event i (ω i))).card) =
      ∑ k ∈ range (Fintype.card ι + 1),
        (Nat.choose (Fintype.card ι) k : ℝ) *
          (p ^ k * (1 - p) ^ (Fintype.card ι - k) * F k) := by
  rw [receiver_mask_law μ event (fun _ ↦ p) htotal htrue (fun b ↦ F (trueSet b).card)]
  rw [mask_support_law p (fun s ↦ F s.card)]
  rw [sum_powerset_apply_card (fun k ↦ p ^ k * (1 - p) ^ (Fintype.card ι - k) * F k)]
  simp only [card_univ, nsmul_eq_mul]

theorem receiver_count_pgf (μ : ∀ i, Ω i → ℝ) (event : ∀ i, Ω i → Bool)
    (p z : ℝ) (htotal : ∀ i, ∑ w, μ i w = 1)
    (htrue : ∀ i, (∑ w, if event i w then μ i w else 0) = p) :
    (∑ ω : (∀ i, Ω i), (∏ i, μ i (ω i)) * z ^ (trueSet (fun i ↦ event i (ω i))).card) =
      (p * z + (1 - p)) ^ Fintype.card ι := by
  rw [receiver_count_law μ event p htotal htrue (fun k ↦ z ^ k), add_pow]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow]
  ring

theorem receiver_upperTail_law (μ : ∀ i, Ω i → ℝ) (event : ∀ i, Ω i → Bool)
    (p : ℝ) (r : ℕ) (htotal : ∀ i, ∑ w, μ i w = 1)
    (htrue : ∀ i, (∑ w, if event i w then μ i w else 0) = p) :
    (∑ ω : (∀ i, Ω i),
        if r ≤ (trueSet (fun i ↦ event i (ω i))).card then (∏ i, μ i (ω i)) else 0) =
      ∑ k ∈ range (Fintype.card ι + 1), if r ≤ k then
        (Nat.choose (Fintype.card ι) k : ℝ) *
          (p ^ k * (1 - p) ^ (Fintype.card ι - k)) else 0 := by
  simpa only [mul_ite, mul_one, mul_zero] using
    (receiver_count_law μ event p htotal htrue fun k ↦ if r ≤ k then 1 else 0)

end Count

end PEqualNP.Outside.L_lib_3363.ProductLaw

namespace PEqualNP.Outside.L_lib_3363.Weights


open Finset
open scoped BigOperators
open PEqualNP.Outside.L_lib_3363.Explore
open PEqualNP.Outside.L_lib_3363.ConcreteCoupling (GraphBits graph)
open PEqualNP.Outside.L_lib_3363.CouplingRoute (Pair mass total_mass)
open PEqualNP.Outside.L_lib_3363.ProductLaw (trueSet mask_support_law)

noncomputable def support {α : Type*} (s : Finset α) (b : s → Bool) : Finset α :=
  (trueSet b).map (Function.Embedding.subtype _)

@[simp] theorem mem_support {α : Type*} (s : Finset α) (b : s → Bool) (i : α) :
    i ∈ support s b ↔ ∃ h : i ∈ s, b ⟨i,h⟩ = true := by
  simp [support,trueSet,Subtype.exists]

theorem support_sum {α : Type*} [DecidableEq α] (s : Finset α) (p : ℝ) (F : Finset α → ℝ) :
    (∑ b : s → Bool, mass p b * F (support s b)) =
      ∑ t ∈ s.powerset, p^t.card * (1-p)^(s.card-t.card) * F t := by
  let e : s ↪ α := Function.Embedding.subtype _
  have hu : (univ : Finset s).map e = s := attach_map_val
  have hp : ((univ : Finset s).powerset.map (mapEmbedding e).toEmbedding) = s.powerset := by
    rw [map_eq_image]
    change ((univ : Finset s).powerset.image (fun t ↦ t.map e)) = s.powerset
    simp_rw [map_eq_image]
    rw [← powerset_image, ← map_eq_image, hu]
  rw [← hp, sum_map]
  change _ = ∑ t ∈ (univ : Finset s).powerset,
    p^(t.map e).card * (1-p)^(s.card-(t.map e).card)*F (t.map e)
  simpa only [mass,support,card_map,Fintype.card_coe] using
    (mask_support_law p (fun t : Finset s ↦ F (t.map e)))

variable {q m : ℕ}

def eligible (q m : ℕ) : Finset (Vertex q m × Vertex q m) :=
  univ.filter (fun e ↦ e.1.1 < e.2.1)

def pairEquiv (q m : ℕ) : Pair q m ≃ eligible q m :=
  Equiv.subtypeEquiv (Equiv.refl _) (by intro x; simp [eligible])

def separateGhost (q m : ℕ) : GraphBits q m ≃ ((Pair q m → Bool) × (Pair q m → Bool)) where
  toFun b := (fun i ↦ b (i,false),fun i ↦ b (i,true))
  invFun rs i := if i.2 then rs.2 i.1 else rs.1 i.1
  left_inv b := by
    ext i
    rcases i with ⟨e,s⟩
    cases s <;> rfl
  right_inv rs := by
    rcases rs with ⟨r,s⟩
    rfl

theorem ghost_mass (p : ℝ) (b : GraphBits q m) :
    mass p b = mass p (separateGhost q m b).1 * mass p (separateGhost q m b).2 := by
  unfold mass
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, separateGhost, Equiv.coe_fn_mk, prod_mul_distrib]
  exact mul_comm _ _

def realBits (r : Pair q m → Bool) : eligible q m → Bool :=
  r ∘ (pairEquiv q m).symm

private theorem bit_sum_reindex {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : β ≃ α) (p : ℝ) (G : (β → Bool) → ℝ) :
    (∑ r : α → Bool, mass p r * G (r ∘ e)) = ∑ s : β → Bool, mass p s * G s := by
  let E : (α → Bool) ≃ (β → Bool) := {
    toFun := fun r ↦ r ∘ e
    invFun := fun s ↦ s ∘ e.symm
    left_inv := fun r ↦ funext (fun i ↦ by simp)
    right_inv := fun s ↦ funext (fun i ↦ by simp) }
  apply Fintype.sum_equiv E
  intro r
  change mass p r * G (r ∘ e) = mass p (r ∘ e) * G (r ∘ e)
  rw [CouplingRoute.mass_reindex]

theorem graph_eq_support (b : GraphBits q m) :
    graph b = support (eligible q m) (realBits (separateGhost q m b).1) := by
  ext i
  simp only [graph, mem_filter, mem_univ, true_and, mem_support]
  constructor
  · rintro ⟨hi,hbit⟩
    refine ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,?_⟩
    exact hbit
  · rintro ⟨hi,hbit⟩
    refine ⟨(mem_filter.mp hi).2,?_⟩
    exact hbit

theorem graph_sum (p : ℝ) (F : Edges q m → ℝ) :
    (∑ b : GraphBits q m, mass p b * F (graph b)) =
      ∑ h ∈ (eligible q m).powerset,
        p^h.card * (1-p)^((eligible q m).card-h.card) * F h := by
  rw [← support_sum (eligible q m) p F]
  let G := fun (rs : (Pair q m → Bool) × (Pair q m → Bool)) ↦
    mass p rs.1 * mass p rs.2 * F (support (eligible q m) (realBits rs.1))
  calc
    _ = ∑ rs, G rs := by
      apply Fintype.sum_equiv (separateGhost q m)
      intro b
      rw [ghost_mass,graph_eq_support]
    _ = ∑ r : Pair q m → Bool, mass p r * F (support (eligible q m) (realBits r)) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun r _ ↦ ?_
      simp only [G]
      trans (mass p r * F (support (eligible q m) (realBits r))) *
        ∑ s : Pair q m → Bool,mass p s
      · rw [mul_sum]
        exact sum_congr rfl fun s _ ↦ by ring
      · rw [total_mass,mul_one]
    _ = _ := bit_sum_reindex (pairEquiv q m).symm p
      (fun s ↦ F (support (eligible q m) s))

def anchorEligible (q m : ℕ) : Anchors q m :=
  univ.filter (fun e ↦ e.1.1 ≠ e.2)

theorem anchorEligible_eq (q m : ℕ) :
    anchorEligible q m = ((univ : Finset (Vertex q m)) ×ˢ (univ : Finset (Fin q))).filter
      (fun e ↦ e.1.1 ≠ e.2) := by
  ext x
  simp [anchorEligible]

theorem eligible_eq (q m : ℕ) :
    eligible q m = ((univ : Finset (Vertex q m)) ×ˢ (univ : Finset (Vertex q m))).filter
      (fun e ↦ e.1.1 < e.2.1) := by
  ext x
  simp [eligible]

open PEqualNP.Outside.L_lib_3363.ConcreteCoupling (MarkBits marks observation_sum)

theorem original_observation_sum (p : ℝ) (D : ℕ)
    (F : (Vertex q m → Finset (Fin q)) → ℝ) :
    (∑ a ∈ (anchorEligible q m).powerset,
      p^a.card * (1-p)^((anchorEligible q m).card-a.card) *
        ∑ h ∈ (eligible q m).powerset,
          p^h.card * (1-p)^((eligible q m).card-h.card) *
            F (missing a h (pin a h D))) =
      ∑ b : anchorEligible q m → Bool, mass p b *
        ∑ f : MarkBits q m, mass p f *
          F (thresholdMissing (support (anchorEligible q m) b) (marks f)
            (colorCount (trace (support (anchorEligible q m) b) (marks f) D))) := by
  let G (a : Anchors q m) := ∑ f : MarkBits q m, mass p f *
    F (thresholdMissing a (marks f) (colorCount (trace a (marks f) D)))
  change _ = ∑ b : anchorEligible q m → Bool, mass p b * G (support (anchorEligible q m) b)
  rw [support_sum (anchorEligible q m) p G]
  refine sum_congr rfl fun a _ ↦ ?_
  exact congrArg (fun x : ℝ ↦ p^a.card * (1-p)^((anchorEligible q m).card-a.card) * x)
    ((graph_sum p (fun h ↦ F (missing a h (pin a h D)))).symm.trans (observation_sum a D p F))

end PEqualNP.Outside.L_lib_3363.Weights

namespace PEqualNP.Outside.L_lib_3363.Band


open Filter Finset
open scoped BigOperators Topology
open PEqualNP.Outside.L_lib_3363.Explore
open PEqualNP.Outside.L_lib_3363.ConcreteCoupling (marks MarkBits trace_mono)
open PEqualNP.Outside.L_lib_3363.Weights (anchorEligible eligible support
  original_observation_sum)
open PEqualNP.Outside.L_lib_3363.CouplingRoute (mass)
open PEqualNP.Outside.L_lib_3363.PinObservation (bad retain tendsto_mass_sandwich)

variable {q m D : ℕ}

abbrev Config (q m : ℕ) := ((anchorEligible q m) → Bool) × MarkBits q m

noncomputable def anchors (ω : Config q m) : Anchors q m := support (anchorEligible q m) ω.1

def colorMarks (ω : Config q m) : Vertex q m → Fin q → ℕ → Prop := marks ω.2

noncomputable def weight (p : ℝ) (ω : Config q m) : ℝ := mass p ω.1 * mass p ω.2

theorem product_mass_nonneg {α : Type*} [Fintype α] {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (bits : α → Bool) : 0 ≤ mass p bits := by
  unfold mass
  refine prod_nonneg fun i _ ↦ ?_
  split
  · exact h₀
  · exact sub_nonneg.mpr h₁

theorem weight_nonneg {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (ω : Config q m) :
    0 ≤ weight p ω :=
  mul_nonneg (product_mass_nonneg h₀ h₁ _) (product_mass_nonneg h₀ h₁ _)

noncomputable def hits (M : Vertex q m → Finset (Fin q)) (k : ℕ) : ℕ :=
  (univ.filter (fun x ↦ k ≤ (M x).card)).card

theorem hits_mono {M N : Vertex q m → Finset (Fin q)} (hMN : ∀ x, M x ⊆ N x) (k : ℕ) :
    hits M k ≤ hits N k := by
  apply card_le_card
  intro x hx
  have hk := (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _,hk.trans (card_le_card (hMN x))⟩

noncomputable def fixed (ω : Config q m) (B : ℕ) (k : ℕ) : ℕ :=
  hits (thresholdMissing (anchors ω) (colorMarks ω) (fun _ ↦ B)) k

noncomputable def actual (ω : Config q m) (D k : ℕ) : ℕ :=
  hits (thresholdMissing (anchors ω) (colorMarks ω)
    (colorCount (trace (anchors ω) (colorMarks ω) D))) k

noncomputable def activated (ω : Config q m) (B : ℕ) (j : Fin q) : ℕ :=
  colorCount (activate (anchors ω) (colorMarks ω) (fun _ ↦ B)) j

abbrev StepCheck (q D : ℕ) := (Fin D × Fin q) × Bool

def stepOK (lo hi : ℕ → ℕ) (ω : Config q m) (i : StepCheck q D) : Prop :=
  let t := i.1.1.val
  let j := i.1.2
  if i.2 then activated ω (hi t) j ≤ hi (t+1) else lo (t+1) ≤ activated ω (lo t) j

theorem trace_band (ω : Config q m) (lo hi : ℕ → ℕ) (h₀ : lo 0 = 0)
    (h : ∀ i : StepCheck q D, stepOK lo hi ω i) :
    ∀ t ≤ D, ∀ j,
      lo t ≤ colorCount (trace (anchors ω) (colorMarks ω) t) j ∧
        colorCount (trace (anchors ω) (colorMarks ω) t) j ≤ hi t := by
  intro t
  induction t with
  | zero => intro _ j; simp [h₀,trace,colorCount]
  | succ t ih =>
    intro ht j
    let i : Fin D := ⟨t,by omega⟩
    have ht' := ih (Nat.le_of_succ_le ht)
    have hL : (fun (_ : Fin q) ↦ lo t) ≤ colorCount (trace (anchors ω) (colorMarks ω) t) :=
      fun j ↦ (ht' j).1
    have hU : colorCount (trace (anchors ω) (colorMarks ω) t) ≤ fun _ ↦ hi t :=
      fun j ↦ (ht' j).2
    have hlow := colorCount_mono (activate_mono (anchors ω) (colorMarks ω) hL) j
    have hhigh := colorCount_mono (activate_mono (anchors ω) (colorMarks ω) hU) j
    have hL' : lo (t+1) ≤ activated ω (lo t) j := h ((i,j),false)
    have hU' : activated ω (hi t) j ≤ hi (t+1) := h ((i,j),true)
    exact ⟨hL'.trans hlow,hhigh.trans hU'⟩

theorem fixed_band (ω : Config q m) (lo hi : ℕ → ℕ) (h₀ : lo 0 = 0)
    (h : ∀ i : StepCheck q D, stepOK lo hi ω i) (k : ℕ) :
    fixed ω (hi D) k ≤ actual ω D k ∧ actual ω D k ≤ fixed ω (lo D) k := by
  have hterm := trace_band ω lo hi h₀ h D le_rfl
  have hL : (fun (_ : Fin q) ↦ lo D) ≤ colorCount (trace (anchors ω) (colorMarks ω) D) :=
    fun j ↦ (hterm j).1
  have hU : colorCount (trace (anchors ω) (colorMarks ω) D) ≤ fun _ ↦ hi D :=
    fun j ↦ (hterm j).2
  exact ⟨hits_mono (fun x ↦ thresholdMissing_antitone _ _ x hU) k,
    hits_mono (fun x ↦ thresholdMissing_antitone _ _ x hL) k⟩

theorem bad_nonneg (x : Prop) : 0 ≤ bad x := by
  unfold bad
  split <;> norm_num

theorem bad_le_sum {I : Type*} [Fintype I] (P : I → Prop) :
    bad (∀ i, P i) ≤ ∑ i, bad (P i) := by
  classical
  by_cases h : ∀ i, P i
  · simpa only [bad, ite_eq_left h] using sum_nonneg (fun i _ ↦ bad_nonneg (P i))
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have hsingle : bad (P i) ≤ ∑ i, bad (P i) :=
      single_le_sum (fun a _ ↦ bad_nonneg (P a)) (mem_univ i)
    simpa only [bad, ite_eq_right h, ite_eq_right hi] using hsingle

theorem bad_mass_union {Ω : Type*} {I : Type*} [Fintype I] (s : Finset Ω)
    (μ : Ω → ℝ) (hμ : ∀ x ∈ s, 0 ≤ μ x) (P : I → Ω → Prop) :
    (∑ x ∈ s, μ x * bad (∀ i, P i x)) ≤ ∑ i, ∑ x ∈ s, μ x * bad (P i x) := by
  rw [sum_comm]
  refine sum_le_sum fun x hx ↦ ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (bad_le_sum (fun i ↦ P i x)) (hμ x hx)

theorem bad_mass_union_limit {Ω : ℕ → Type*} {I : Type*} [Fintype I]
    (s : (m : ℕ) → Finset (Ω m)) (μ : (m : ℕ) → Ω m → ℝ)
    (hμ : ∀ m x, x ∈ s m → 0 ≤ μ m x)
    (P : I → (m : ℕ) → Ω m → Prop)
    (h : ∀ i, Tendsto (fun m ↦ ∑ x ∈ s m, μ m x * bad (P i m x)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∑ x ∈ s m, μ m x * bad (∀ i, P i m x)) atTop (𝓝 0) := by
  apply squeeze_zero'
    (Eventually.of_forall (fun m ↦ sum_nonneg
      (fun x hx ↦ mul_nonneg (hμ m x hx) (bad_nonneg _))))
    (Eventually.of_forall (fun m ↦ bad_mass_union (s m) (μ m) (hμ m) (fun i ↦ P i m)))
  simpa only [sum_const_zero] using
    (tendsto_finsetSum (univ : Finset I) fun i _ ↦ h i)

noncomputable def keepAt (u m : ℕ) (center ε : ℝ) : Prop :=
  |(u : ℝ) / Real.sqrt (m : ℝ) - center| < ε

theorem keep_between {u v w m : ℕ} {center ε : ℝ} (huv : u ≤ v) (hvw : v ≤ w)
    (hu : keepAt u m center ε) (hw : keepAt w m center ε) :
    keepAt v m center ε := by
  unfold keepAt at hu hw ⊢
  have hl := sub_le_sub_right (div_le_div_of_nonneg_right
    (show (u : ℝ) ≤ v by exact_mod_cast huv) (Real.sqrt_nonneg (m : ℝ))) center
  have hh := sub_le_sub_right (div_le_div_of_nonneg_right
    (show (v : ℝ) ≤ w by exact_mod_cast hvw) (Real.sqrt_nonneg (m : ℝ))) center
  exact abs_lt.mpr ⟨(abs_lt.mp hu).1.trans_le hl,hh.trans_lt (abs_lt.mp hw).2⟩

def capFor (lo hi : ℕ → ℕ) (b : Bool) (t : ℕ) : ℕ :=
  if b then hi t else lo t

def fullCheck (lo hi : ℕ → ℕ) (center ε : ℝ) (ω : Config q m) :
    (StepCheck q D ⊕ Bool) → Prop :=
  Sum.elim (stepOK lo hi ω) (fun b ↦ keepAt (fixed ω (capFor lo hi b D) 1) m center ε)

theorem observation_as_configs (p : ℝ) (D : ℕ)
    (F : (Vertex q m → Finset (Fin q)) → ℝ) :
    (∑ a ∈ (anchorEligible q m).powerset,
      p^a.card * (1-p)^((anchorEligible q m).card-a.card) *
        ∑ h ∈ (eligible q m).powerset,
          p^h.card * (1-p)^((eligible q m).card-h.card) * F (missing a h (pin a h D))) =
      ∑ ω : Config q m, weight p ω *
        F (thresholdMissing (anchors ω) (colorMarks ω)
          (colorCount (trace (anchors ω) (colorMarks ω) D))) := by
  rw [original_observation_sum p D F,Fintype.sum_prod_type]
  exact sum_congr rfl fun b _ ↦ by simp only [weight,anchors,colorMarks,mul_sum,mul_assoc]

theorem product_limit (q D : ℕ) (p : ℕ → ℝ) (hp : ∀ m, 0 ≤ p m ∧ p m ≤ 1)
    (lo hi : ℕ → ℕ → ℕ) (h₀ : ∀ m, lo m 0 = 0) {center ε z limit : ℝ}
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1)
    (hSteps : ∀ i : StepCheck q D,
      Tendsto (fun m ↦ ∑ ω : Config q m,
        weight (p m) ω * bad (stepOK (lo m) (hi m) ω i)) atTop (𝓝 0))
    (hFinal : ∀ b : Bool, Tendsto (fun m ↦ ∑ ω : Config q m,
      weight (p m) ω * bad (keepAt (fixed ω (capFor (lo m) (hi m) b D) 1) m center ε))
      atTop (𝓝 0))
    (hPgf : ∀ b : Bool, Tendsto (fun m ↦ ∑ ω : Config q m,
      weight (p m) ω * z^(fixed ω (capFor (lo m) (hi m) b D) 2)) atTop (𝓝 limit)) :
    Tendsto (fun m ↦ ∑ ω : Config q m, weight (p m) ω *
      retain (keepAt (actual ω D 1) m center ε) (z^(actual ω D 2))) atTop (𝓝 limit) := by
  let P : (StepCheck q D ⊕ Bool) → (m : ℕ) → Config q m → Prop :=
    fun i m ω ↦ fullCheck (lo m) (hi m) center ε ω i
  have hmass (m : ℕ) (ω : Config q m) (_ : ω ∈ univ) : 0 ≤ weight (p m) ω :=
    weight_nonneg (hp m).1 (hp m).2 ω
  have hUnion := bad_mass_union_limit (fun m ↦ univ : (m : ℕ) → Finset (Config q m))
    (fun m ω ↦ weight (p m) ω) hmass P (fun i ↦ by
      rcases i with i | b
      · exact hSteps i
      · exact hFinal b)
  have ho (m : ℕ) (ω : Config q m) (_ : ω ∈ univ) (hg : ∀ i, P i m ω) :
      keepAt (actual ω D 1) m center ε ∧
        fixed ω (hi m D) 2 ≤ actual ω D 2 ∧ actual ω D 2 ≤ fixed ω (lo m D) 2 := by
    have hs : ∀ i : StepCheck q D, stepOK (lo m) (hi m) ω i := fun i ↦ hg (.inl i)
    have hH : keepAt (fixed ω (hi m D) 1) m center ε := hg (.inr true)
    have hL : keepAt (fixed ω (lo m D) 1) m center ε := hg (.inr false)
    have hu := fixed_band (D := D) ω (lo m) (hi m) (h₀ m) hs 1
    exact ⟨keep_between hu.1 hu.2 hH hL,fixed_band (D := D) ω (lo m) (hi m) (h₀ m) hs 2⟩
  exact tendsto_mass_sandwich (fun m ↦ univ : (m : ℕ) → Finset (Config q m))
    (fun m ω ↦ weight (p m) ω) (fun m ω ↦ ∀ i, P i m ω)
    (fun m ω ↦ keepAt (actual ω D 1) m center ε)
    (fun m ω ↦ fixed ω (hi m D) 2) (fun _ ω ↦ actual ω D 2)
    (fun m ω ↦ fixed ω (lo m D) 2) hz₀ hz₁ hmass ho (hPgf false) (hPgf true) hUnion

end PEqualNP.Outside.L_lib_3363.Band

namespace PEqualNP.Outside.L_lib_3363.FixedCutoff


open scoped BigOperators Classical
open Finset ProductLaw

abbrev Vertex (q m : ℕ) := Fin q × Fin m
abbrev OtherColor {q : ℕ} (c : Fin q) := {j : Fin q // j ≠ c}
abbrev Trials (m : ℕ) := Option (Fin m) → Bool
abbrev Row {q : ℕ} (c : Fin q) (m : ℕ) := OtherColor c → Trials m
abbrev Samples {q : ℕ} {X : Type*} (color : X → Fin q) (m : ℕ) :=
  (x : X) → Row (color x) m

variable {q m : ℕ}

noncomputable def trialMass (p : ℝ) (b : Trials m) : ℝ :=
  ∏ i, if b i then p else 1 - p

noncomputable def rowMass (p : ℝ) {c : Fin q} (b : Row c m) : ℝ :=
  ∏ j, trialMass p (b j)

def isMissing (n : ℕ) (b : Trials m) : Bool :=
  decide (∀ i ∈ markPrefix m n, b i = false)

def missingCount {c : Fin q} (n : ℕ) (b : Row c m) : ℕ :=
  (trueSet (fun j ↦ isMissing n (b j))).card

noncomputable def missProb (p : ℝ) (m n : ℕ) : ℝ := (1 - p) ^ (1 + min m n)

noncomputable def tail (p : ℝ) (d r : ℕ) : ℝ :=
  ∑ k ∈ range (d + 1), if r ≤ k then
    (d.choose k : ℝ) * (p ^ k * (1 - p) ^ (d - k)) else 0

theorem otherColor_card (c : Fin q) : Fintype.card (OtherColor c) = q - 1 := by
  rw [Fintype.card_subtype_compl (fun j : Fin q ↦ j = c), Fintype.card_subtype_eq,
    Fintype.card_fin]

theorem trialMass_total (p : ℝ) (m : ℕ) : ∑ b : Trials m, trialMass p b = 1 := by
  unfold trialMass Trials
  rw [← Fintype.prod_sum (fun (_ : Option (Fin m)) (b : Bool) ↦ if b then p else 1 - p)]
  simp

theorem rowMass_total (p : ℝ) (c : Fin q) (m : ℕ) : ∑ b : Row c m, rowMass p b = 1 := by
  unfold rowMass Row
  rw [← Fintype.prod_sum (fun (_ : OtherColor c) (b : Trials m) ↦ trialMass p b)]
  simp [trialMass_total]

theorem missing_mass (p : ℝ) (m n : ℕ) :
    (∑ b : Trials m, if isMissing n b then trialMass p b else 0) = missProb p m n := by
  simpa [isMissing, trialMass, missProb] using markPrefix_false_mass p m n

theorem row_tail (p : ℝ) (c : Fin q) (m n r : ℕ) :
    (∑ b : Row c m, if r ≤ missingCount n b then rowMass p b else 0) =
      tail (missProb p m n) (q - 1) r := by
  unfold tail
  rw [← otherColor_card c]
  exact receiver_upperTail_law (ι := OtherColor c) (Ω := fun _ ↦ Trials m)
    (fun _ b ↦ trialMass p b) (fun _ b ↦ isMissing n b) (missProb p m n) r
    (fun _ ↦ trialMass_total p m) (fun _ ↦ missing_mass p m n)

theorem row_pinned (p : ℝ) (c : Fin q) (m n : ℕ) :
    (∑ b : Row c m, if missingCount n b = 0 then rowMass p b else 0) =
      (1 - missProb p m n) ^ (q-1) := by
  have hzero (b : Row c m) : missingCount n b = 0 ↔ ∀ j, isMissing n (b j) = false := by
    simp [missingCount, trueSet, card_eq_zero, filter_eq_empty_iff]
  have hmass : (∑ b : Trials m, if isMissing n b = false then trialMass p b else 0) =
      1 - missProb p m n := by
    have hsplit :
        (∑ b : Trials m, if isMissing n b = false then trialMass p b else 0) +
          (∑ b : Trials m, if isMissing n b then trialMass p b else 0) =
            ∑ b : Trials m, trialMass p b := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun b _ ↦ by cases isMissing n b <;> simp
    rw [trialMass_total, missing_mass] at hsplit
    exact eq_sub_of_add_eq hsplit
  unfold rowMass
  simp_rw [hzero]
  rw [product_event (fun _ b ↦ trialMass p b) (fun _ b ↦ isMissing n b = false)]
  simp [hmass]

section Grid

variable {X : Type*} [Fintype X] [DecidableEq X] (color : X → Fin q)

noncomputable def samplesMass (p : ℝ) (s : Samples color m) : ℝ :=
  ∏ x, rowMass p (s x)

def countAtLeast (n r : ℕ) (s : Samples color m) : ℕ :=
  (trueSet (fun x ↦ decide (r ≤ missingCount n (s x)))).card

def countPinned (n : ℕ) (s : Samples color m) : ℕ :=
  (trueSet (fun x ↦ decide (missingCount n (s x) = 0))).card

theorem samplesMass_total (p : ℝ) : ∑ s : Samples color m, samplesMass color p s = 1 := by
  unfold samplesMass
  rw [← Fintype.prod_sum (fun (x : X) (b : Row (color x) m) ↦ rowMass p b)]
  simp [rowMass_total]

theorem atLeast_count_law (p : ℝ) (n r : ℕ) (F : ℕ → ℝ) :
    let ρ := tail (missProb p m n) (q-1) r
    (∑ s : Samples color m, samplesMass color p s * F (countAtLeast color n r s)) =
      ∑ k ∈ range (Fintype.card X + 1),
        (Nat.choose (Fintype.card X) k : ℝ) *
          (ρ ^ k * (1 - ρ) ^ (Fintype.card X - k) * F k) := by
  apply receiver_count_law (ι := X) (Ω := fun x ↦ Row (color x) m)
    (fun _ b ↦ rowMass p b) (fun _ b ↦ decide (r ≤ missingCount n b)) _
    (fun x ↦ rowMass_total p (color x) m)
  intro x
  simpa using row_tail p (color x) m n r

theorem pinned_count_law (p : ℝ) (n : ℕ) (F : ℕ → ℝ) :
    let ρ := (1 - missProb p m n) ^ (q-1)
    (∑ s : Samples color m, samplesMass color p s * F (countPinned color n s)) =
      ∑ k ∈ range (Fintype.card X + 1),
        (Nat.choose (Fintype.card X) k : ℝ) *
          (ρ ^ k * (1 - ρ) ^ (Fintype.card X - k) * F k) := by
  apply receiver_count_law (ι := X) (Ω := fun x ↦ Row (color x) m)
    (fun _ b ↦ rowMass p b) (fun _ b ↦ decide (missingCount n b = 0)) _
    (fun x ↦ rowMass_total p (color x) m)
  intro x
  simpa using row_pinned p (color x) m n

theorem atLeast_count_pgf (p z : ℝ) (n r : ℕ) :
    let ρ := tail (missProb p m n) (q-1) r
    (∑ s : Samples color m, samplesMass color p s * z ^ countAtLeast color n r s) =
      (ρ * z + (1 - ρ)) ^ Fintype.card X := by
  apply receiver_count_pgf (ι := X) (Ω := fun x ↦ Row (color x) m)
    (fun _ b ↦ rowMass p b) (fun _ b ↦ decide (r ≤ missingCount n b)) _ z
    (fun x ↦ rowMass_total p (color x) m)
  intro x
  simpa using row_tail p (color x) m n r

end Grid

end PEqualNP.Outside.L_lib_3363.FixedCutoff

namespace PEqualNP.Outside.L_lib_3363.FixedBridge


open scoped BigOperators Classical
open Finset
open PEqualNP.Outside.L_lib_3363.FixedCutoff
open PEqualNP.Outside.L_lib_3363.ConcreteCoupling (MarkBits marks)
open PEqualNP.Outside.L_lib_3363.CouplingRoute (Slot mass)
open PEqualNP.Outside.L_lib_3363.Weights (anchorEligible support mem_support)
open PEqualNP.Outside.L_lib_3363.ProductLaw (trueSet markPrefix_false_iff coordinate_expectation)

variable {q m : ℕ}

abbrev AnchorBits (q m : ℕ) := anchorEligible q m → Bool
abbrev Grid (q m : ℕ) := Samples (fun x : Vertex q m ↦ x.1) m

def anchorIndex : (Σ x : Vertex q m, OtherColor x.1) ≃ anchorEligible q m where
  toFun s := ⟨(s.1, s.2.val), by simp [anchorEligible, s.2.property.symm]⟩
  invFun e := ⟨e.val.1, ⟨e.val.2, (mem_filter.mp e.property).2.symm⟩⟩
  left_inv s := by cases s; rfl
  right_inv s := by cases s; rfl

def markIndex : (Σ x : Vertex q m, OtherColor x.1 × Fin m) ≃ Slot q m where
  toFun s := ⟨(s.1, (s.2.1.val, s.2.2)), s.2.1.property.symm⟩
  invFun e := ⟨e.val.1, (⟨e.val.2.1, e.property.symm⟩, e.val.2.2)⟩
  left_inv s := by cases s; rfl
  right_inv s := by cases s; rfl

def join (a : AnchorBits q m) (f : MarkBits q m) : Grid q m :=
  fun x j i ↦ match i with
    | none => a (anchorIndex ⟨x,j⟩)
    | some i => f (markIndex ⟨x,j,i⟩)

def joinEquiv : (AnchorBits q m × MarkBits q m) ≃ Grid q m where
  toFun s := join s.1 s.2
  invFun s := (fun e ↦ s (anchorIndex.symm e).1 (anchorIndex.symm e).2 none,
    fun e ↦ s (markIndex.symm e).1 (markIndex.symm e).2.1 (some (markIndex.symm e).2.2))
  left_inv s := by
    apply Prod.ext <;> funext i <;> simp [join]
  right_inv s := by
    funext x j i
    cases i <;> rfl

theorem join_mass (p : ℝ) (a : AnchorBits q m) (f : MarkBits q m) :
    samplesMass (fun x : Vertex q m ↦ x.1) p (join a f) = mass p a * mass p f := by
  unfold samplesMass rowMass trialMass mass
  simp only [Fintype.prod_option, prod_mul_distrib]
  congr 1
  · rw [← Fintype.prod_sigma']
    exact anchorIndex.prod_comp (fun i ↦ if a i then p else 1-p)
  · conv_lhs =>
      enter [2,x]
      rw [← Fintype.prod_prod_type']
    rw [← Fintype.prod_sigma']
    exact markIndex.prod_comp (fun i ↦ if f i then p else 1-p)

theorem joined_sum (p : ℝ) (F : Grid q m → ℝ) :
    (∑ a : AnchorBits q m, mass p a * ∑ f : MarkBits q m, mass p f * F (join a f)) =
      ∑ s : Grid q m, samplesMass (fun x : Vertex q m ↦ x.1) p s * F s := by
  simp_rw [mul_sum, ← mul_assoc]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv joinEquiv
  intro s
  change mass p s.1 * mass p s.2 * F (join s.1 s.2) =
    samplesMass (fun x : Vertex q m ↦ x.1) p (join s.1 s.2) * F (join s.1 s.2)
  rw [join_mass]

theorem missing_eq (a : AnchorBits q m) (f : MarkBits q m) (n : ℕ)
    (x : Vertex q m) :
    (trueSet (fun j : OtherColor x.1 ↦ isMissing n (join a f x j))).map
      (Function.Embedding.subtype _) =
        Explore.thresholdMissing (support (anchorEligible q m) a) (marks f) (fun _ ↦ n) x := by
  ext j
  rw [Explore.mem_thresholdMissing]
  by_cases hc : j ≠ x.1
  · let j' : OtherColor x.1 := ⟨j,hc⟩
    have ha : (x,j) ∉ support (anchorEligible q m) a ↔ a (anchorIndex ⟨x,j'⟩) = false := by
      rw [mem_support]
      have he : (∃ h : (x,j) ∈ anchorEligible q m, a ⟨(x,j),h⟩ = true) ↔
          a (anchorIndex ⟨x,j'⟩) = true :=
        ⟨fun ⟨_,hb⟩ ↦ hb, fun hb ↦ ⟨(anchorIndex ⟨x,j'⟩).property,hb⟩⟩
      rw [he, Bool.eq_false_iff]
    have hf : (¬ ∃ i < n, marks f x j i) ↔
        ∀ i : Fin m, i.val < n → f (markIndex ⟨x,j',i⟩) = false := by
      constructor
      · intro h i hi
        exact Bool.eq_false_of_not_eq_true (fun hb ↦ h ⟨i.val,hi,hc.symm,i.isLt,hb⟩)
      · rintro h ⟨i,hi,hcol,hm,hb⟩
        exact Bool.noConfusion ((h ⟨i,hm⟩ hi).symm.trans hb)
    have hmemb : j ∈ (trueSet (fun k : OtherColor x.1 ↦ isMissing n (join a f x k))).map
        (Function.Embedding.subtype _) ↔ isMissing n (join a f x j') = true := by
      simp only [mem_map, mem_filter, mem_univ, true_and, trueSet, Function.Embedding.subtype_apply]
      exact ⟨fun ⟨k,hk,he⟩ ↦ (Subtype.ext he : k = j') ▸ hk, fun h ↦ ⟨j',h,rfl⟩⟩
    rw [hmemb, isMissing, decide_eq_true_eq, markPrefix_false_iff, ha, hf]
    simp [hc, join]
  · have hc' : j = x.1 := not_ne_iff.mp hc
    subst j
    simp [mem_map]

theorem missingCount_eq (a : AnchorBits q m) (f : MarkBits q m) (n : ℕ)
    (x : Vertex q m) :
    missingCount n (join a f x) =
      (Explore.thresholdMissing (support (anchorEligible q m) a) (marks f) (fun _ ↦ n) x).card := by
  rw [← missing_eq a f n x, card_map]
  rfl

abbrev ColorSamples (m : ℕ) (j : Fin q) := Samples (fun _ : Fin m ↦ j) m

def separateColors : Grid q m ≃ ((j : Fin q) → ColorSamples m j) where
  toFun s j i := s (j,i)
  invFun s x := s x.1 x.2
  left_inv s := funext fun x ↦ by cases x; rfl
  right_inv _ := rfl

theorem sum_one_color (p : ℝ) (j : Fin q) (F : ColorSamples m j → ℝ) :
    (∑ s : Grid q m, samplesMass (fun x : Vertex q m ↦ x.1) p s * F (fun i ↦ s (j,i))) =
      ∑ s : ColorSamples m j, samplesMass (fun _ : Fin m ↦ j) p s * F s := by
  calc
    _ = ∑ s : ((c : Fin q) → ColorSamples m c),
        (∏ c, samplesMass (fun _ : Fin m ↦ c) p (s c)) * F (s j) := by
      apply Fintype.sum_equiv separateColors
      intro s
      change samplesMass _ p s * F (fun i ↦ s (j,i)) =
        (∏ c, samplesMass (fun _ : Fin m ↦ c) p (fun i ↦ s (c,i))) * F (fun i ↦ s (j,i))
      simp only [samplesMass, Fintype.prod_prod_type]
    _ = _ := coordinate_expectation (fun c s ↦ samplesMass (fun _ : Fin m ↦ c) p s)
      (fun c ↦ samplesMass_total (m := m) (fun _ : Fin m ↦ c) p) j F

theorem atLeast_eq (a : AnchorBits q m) (f : MarkBits q m) (n r : ℕ) :
    countAtLeast (fun x : Vertex q m ↦ x.1) n r (join a f) =
      (univ.filter fun x ↦ r ≤ (Explore.thresholdMissing (support (anchorEligible q m) a)
        (marks f) (fun _ ↦ n) x).card).card := by
  unfold countAtLeast trueSet
  congr 1
  ext x
  simp [missingCount_eq]

theorem pinned_eq (a : AnchorBits q m) (f : MarkBits q m) (n : ℕ) (j : Fin q) :
    countPinned (fun _ : Fin m ↦ j) n (fun i ↦ join a f (j,i)) =
      Explore.colorCount (Explore.activate (support (anchorEligible q m) a)
        (marks f) (fun _ ↦ n)) j := by
  let intoColor : Fin m ↪ Vertex q m := ⟨fun i ↦ (j,i), fun _ _ h ↦ congrArg Prod.snd h⟩
  unfold countPinned Explore.colorCount
  rw [← card_map intoColor]
  congr 1
  ext x
  rcases x with ⟨c,i⟩
  by_cases hc : c = j
  · subst c
    simp [intoColor, trueSet, missingCount_eq, card_eq_zero, Explore.activate]
    constructor
    · rintro ⟨i',hm,he⟩
      have hindex : i' = i := congrArg Prod.snd he
      simpa only [hindex] using hm
    · intro hm
      exact ⟨i,hm,rfl⟩
  · simp [intoColor, trueSet, hc]
    intro i' _ he
    exact hc (congrArg Prod.fst he).symm

theorem raw_pinned_law (p : ℝ) (n : ℕ) (j : Fin q) (F : ℕ → ℝ) :
    let ρ := (1 - missProb p m n) ^ (q-1)
    (∑ a : AnchorBits q m, mass p a * ∑ f : MarkBits q m, mass p f *
      F (Explore.colorCount (Explore.activate (support (anchorEligible q m) a)
        (marks f) (fun _ ↦ n)) j)) =
      ∑ k ∈ range (m + 1), (m.choose k : ℝ) * (ρ ^ k * (1 - ρ) ^ (m - k) * F k) := by
  dsimp only
  simp_rw [← pinned_eq]
  rw [joined_sum p (fun s : Grid q m ↦ F (countPinned (fun _ : Fin m ↦ j) n (fun i ↦ s (j,i)))),
    sum_one_color p j (fun s ↦ F (countPinned (fun _ : Fin m ↦ j) n s))]
  simpa only [Fintype.card_fin] using pinned_count_law (m := m) (fun _ : Fin m ↦ j) p n F

theorem raw_atLeast_law (p : ℝ) (n r : ℕ) (F : ℕ → ℝ) :
    let ρ := tail (missProb p m n) (q-1) r
    (∑ a : AnchorBits q m, mass p a * ∑ f : MarkBits q m, mass p f *
      F ((univ.filter fun x ↦ r ≤ (Explore.thresholdMissing (support (anchorEligible q m) a)
        (marks f) (fun _ ↦ n) x).card).card)) =
      ∑ k ∈ range (q*m + 1), ((q*m).choose k : ℝ) * (ρ ^ k * (1 - ρ) ^ (q*m - k) * F k) := by
  dsimp only
  simp_rw [← atLeast_eq]
  rw [joined_sum p (fun s : Grid q m ↦ F (countAtLeast (fun x : Vertex q m ↦ x.1) n r s))]
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    atLeast_count_law (m := m) (fun x : Vertex q m ↦ x.1) p n r F

theorem raw_atLeast_pgf (p z : ℝ) (n r : ℕ) :
    let ρ := tail (missProb p m n) (q-1) r
    (∑ a : AnchorBits q m, mass p a * ∑ f : MarkBits q m, mass p f *
      z ^ (univ.filter fun x ↦ r ≤ (Explore.thresholdMissing (support (anchorEligible q m) a)
        (marks f) (fun _ ↦ n) x).card).card) = (ρ * z + (1-ρ)) ^ (q*m) := by
  dsimp only
  simp_rw [← atLeast_eq]
  rw [joined_sum p (fun s : Grid q m ↦ z ^ countAtLeast (fun x : Vertex q m ↦ x.1) n r s)]
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    atLeast_count_pgf (m := m) (fun x : Vertex q m ↦ x.1) p z n r

end PEqualNP.Outside.L_lib_3363.FixedBridge

namespace PEqualNP.Outside.L_lib_3363.StepMargins


open Finset Filter
open scoped BigOperators Topology
open PEqualNP.Outside.L_lib_3363.Band
open PEqualNP.Outside.L_lib_3363.FixedBridge (raw_pinned_law)
open PEqualNP.Outside.L_lib_3363.FixedCutoff (missProb)
open PEqualNP.Outside.L_lib_3363.ProductLaw (binomial_to_powerset)
open PEqualNP.Outside.L_lib_3363.PinObservation (bad)

variable {q m D : ℕ}

noncomputable def activationProb (q m : ℕ) (p : ℝ) (N : ℕ) : ℝ :=
  (1 - missProb p m N)^(q-1)

def validStep (lo hi : ℕ → ℕ) (t : ℕ) (b : Bool) (k : ℕ) : Prop :=
  if b then k ≤ hi (t+1) else lo (t+1) ≤ k

theorem stepOK_iff (lo hi : ℕ → ℕ) (ω : Config q m) (i : StepCheck q D) :
    stepOK lo hi ω i ↔ validStep lo hi i.1.1 i.2
      (activated ω (capFor lo hi i.2 i.1.1) i.1.2) := by
  rcases i with ⟨⟨t,j⟩,b⟩
  cases b <;> simp [stepOK,validStep,capFor]

theorem activated_powerset_sum (p : ℝ) (N : ℕ) (j : Fin q) (F : ℕ → ℝ) :
    (∑ ω : Config q m, weight p ω * F (activated ω N j)) =
      ∑ a ∈ (univ : Finset (Fin m)).powerset,
        PEqualNP.Outside.L_lib_3363.PinObservation.mass (activationProb q m p N) m a.card * F a.card := by
  rw [Fintype.sum_prod_type]
  have hl := raw_pinned_law (q := q) (m := m) p N j F
  dsimp only at hl
  have hs := binomial_to_powerset (univ : Finset (Fin m)) (activationProb q m p N) F
  simp only [card_univ,Fintype.card_fin] at hs
  calc
    _ = _ := by
      refine Eq.trans ?_ hl
      refine sum_congr rfl fun a _ ↦ ?_
      simp only [weight,activated,anchors,colorMarks,mul_sum,mul_assoc]
    _ = _ := hs

theorem step_bad_mass (p : ℝ) (lo hi : ℕ → ℕ) (i : StepCheck q D) :
    (∑ ω : Config q m, weight p ω * bad (stepOK lo hi ω i)) =
      ∑ a ∈ (univ : Finset (Fin m)).powerset,
        PEqualNP.Outside.L_lib_3363.PinObservation.mass (activationProb q m p (capFor lo hi i.2 i.1.1)) m a.card *
          bad (validStep lo hi i.1.1 i.2 a.card) := by
  simpa only [stepOK_iff] using
    activated_powerset_sum (m := m) p (capFor lo hi i.2 i.1.1) i.1.2
      (fun k ↦ bad (validStep lo hi i.1.1 i.2 k))

end PEqualNP.Outside.L_lib_3363.StepMargins

namespace PEqualNP.Outside.L_lib_3363.FinalMargins


open Finset Filter
open scoped BigOperators Topology
open PEqualNP.Outside.L_lib_3363.Explore (Vertex)
open PEqualNP.Outside.L_lib_3363.Band
open PEqualNP.Outside.L_lib_3363.FixedBridge (AnchorBits Grid join joined_sum missingCount_eq)
open PEqualNP.Outside.L_lib_3363.FixedCutoff (countAtLeast samplesMass atLeast_count_law
  atLeast_count_pgf missProb tail)
open PEqualNP.Outside.L_lib_3363.ConcreteCoupling (MarkBits)
open PEqualNP.Outside.L_lib_3363.ProductLaw (trueSet)
open PEqualNP.Outside.L_lib_3363.PinObservation (upperTail bad mass_count_bad_limit binomial_pgf_limit)

variable {q m : ℕ}

theorem tail_eq (p : ℝ) (d k : ℕ) : tail p d k = upperTail d k p := by
  unfold tail upperTail
  refine sum_congr rfl fun l _ ↦ ?_
  by_cases h : k ≤ l <;> simp [h,PEqualNP.Outside.L_lib_3363.PinObservation.mass]

theorem fixed_eq_grid (a : AnchorBits q m) (f : MarkBits q m) (N k : ℕ) :
    fixed (a,f) N k = countAtLeast (fun x : Vertex q m ↦ x.1) N k (join a f) := by
  unfold fixed hits countAtLeast trueSet
  congr 1
  ext x
  simp only [mem_filter,mem_univ,true_and,decide_eq_true_eq,missingCount_eq,anchors,colorMarks]
  exact ⟨fun hx ↦ (mem_filter.mp hx).2,fun hx ↦ mem_filter.mpr ⟨mem_univ _,hx⟩⟩

theorem fixed_grid_sum (p : ℝ) (N k : ℕ) (F : ℕ → ℝ) :
    (∑ ω : Config q m, weight p ω * F (fixed ω N k)) =
      ∑ s : Grid q m, samplesMass (fun x : Vertex q m ↦ x.1) p s *
        F (countAtLeast (fun x : Vertex q m ↦ x.1) N k s) := by
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (joined_sum p
    (fun s : Grid q m ↦ F (countAtLeast (fun x : Vertex q m ↦ x.1) N k s)))
  refine sum_congr rfl fun a _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun f _ ↦ by rw [fixed_eq_grid,weight,mul_assoc]

theorem fixed_powerset_sum (p : ℝ) (N k : ℕ) (F : ℕ → ℝ) :
    (∑ ω : Config q m, weight p ω * F (fixed ω N k)) =
      ∑ s ∈ (univ : Finset (Vertex q m)).powerset,
        PEqualNP.Outside.L_lib_3363.PinObservation.mass (upperTail (q-1) k (missProb p m N)) (q*m) s.card * F s.card := by
  rw [fixed_grid_sum p N k F,
    sum_powerset_apply_card (fun l ↦
      PEqualNP.Outside.L_lib_3363.PinObservation.mass (upperTail (q-1) k (missProb p m N)) (q*m) l * F l)]
  have hcard : Fintype.card (Vertex q m) = q*m := by simp [Vertex]
  have hh := atLeast_count_law (m := m) (fun x : Vertex q m ↦ x.1) p N k F
  dsimp only at hh
  rw [hcard] at hh
  simpa only [card_univ,hcard,nsmul_eq_mul,tail_eq,PEqualNP.Outside.L_lib_3363.PinObservation.mass] using hh

theorem fixed_pgf (p z : ℝ) (N k : ℕ) :
    (∑ ω : Config q m, weight p ω * z^(fixed ω N k)) =
      (upperTail (q-1) k (missProb p m N) * z +
        (1 - upperTail (q-1) k (missProb p m N)))^(q*m) := by
  rw [fixed_grid_sum p N k (fun l ↦ z^l)]
  have hh := atLeast_count_pgf (m := m) (fun x : Vertex q m ↦ x.1) p z N k
  dsimp only at hh
  have hcard : Fintype.card (Vertex q m) = q*m := by simp [Vertex]
  simpa only [hcard,tail_eq] using hh

theorem upperTail_unit_interval {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (d k : ℕ) :
    0 ≤ upperTail d k p ∧ upperTail d k p ≤ 1 := by
  let s : Finset (Fin d) := univ
  have hcard : s.card = d := by simp [s]
  have ht : upperTail d k p = ∑ a ∈ s.powerset,
      if k ≤ a.card then PEqualNP.Outside.L_lib_3363.PinObservation.mass p d a.card else 0 := by
    rw [sum_powerset_apply_card (fun l ↦ if k ≤ l then PEqualNP.Outside.L_lib_3363.PinObservation.mass p d l else 0),
      hcard]
    unfold upperTail
    refine sum_congr rfl fun l _ ↦ ?_
    by_cases hk : k ≤ l <;> simp [hk,nsmul_eq_mul]
  rw [ht]
  constructor
  · apply sum_nonneg
    intro a h
    split
    · exact PEqualNP.Outside.L_lib_3363.PinObservation.mass_nonneg hp₀ hp₁ _ _
    · exact le_rfl
  · rw [← PEqualNP.Outside.L_lib_3363.PinObservation.mass_total s p, hcard]
    apply sum_le_sum
    intro a h
    split
    · exact le_rfl
    · exact PEqualNP.Outside.L_lib_3363.PinObservation.mass_nonneg hp₀ hp₁ _ _

theorem terminal_limits (q : ℕ) {p : ℕ → ℝ} (hp : ∀ m, 0 ≤ p m ∧ p m ≤ 1)
    (hp₀ : Tendsto p atTop (𝓝 0))
    (hplog : Tendsto (fun m : ℕ ↦ p m * Real.log (m : ℝ)) atTop (𝓝 0))
    {N : ℕ → ℕ} (hN : ∀ᶠ m in atTop, N m ≤ m) {c ε : ℝ} (hε : 0 < ε) (z : ℝ)
    (hc : Tendsto (fun m : ℕ ↦ 2*((N m + 1 : ℕ) : ℝ)*p m - Real.log (m : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun m : ℕ ↦ ∑ ω : Config q m,
      weight (p m) ω * bad (keepAt (fixed ω (N m) 1) m
          ((q : ℝ)*((q-1 : ℕ) : ℝ)*Real.exp (-c/2)) ε)) atTop (𝓝 0) ∧
    Tendsto (fun m : ℕ ↦ ∑ ω : Config q m, weight (p m) ω * z^(fixed ω (N m) 2))
      atTop (𝓝 (Real.exp ((q : ℝ) * ((q-1).choose 2 : ℝ) * Real.exp (-c) * (z-1)))) := by
  let μ (m : ℕ) := missProb (p m) m (N m)
  have hscaled : Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ) * μ m) atTop
      (𝓝 (Real.exp (-c/2))) := by
    refine (Scale.miss_probability hp₀ hplog hc).congr' ?_
    filter_upwards [hN] with m hm
    simp [μ,missProb,min_eq_right hm, Nat.add_comm]
  have hsqrt : Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto μ atTop (𝓝 0) := by
    have hh := hscaled.mul hsqrt.inv_tendsto_atTop
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hpos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
    change Real.sqrt (m : ℝ) * μ m * (Real.sqrt (m : ℝ))⁻¹ = μ m
    field_simp
  have h1 := PEqualNP.Outside.L_lib_3363.PinObservation.scaled_upperTail (d := q-1) (r := 1) hzero hscaled
  simp only [pow_one,Nat.choose_one_right] at h1
  have h2 : Tendsto (fun m : ℕ ↦ (m : ℝ) * upperTail (q-1) 2 (μ m)) atTop
      (𝓝 (((q-1).choose 2 : ℝ) * Real.exp (-c))) := by
    have hh := PEqualNP.Outside.L_lib_3363.PinObservation.scaled_upperTail (d := q-1) (r := 2) hzero hscaled
    simp only [Real.sq_sqrt (Nat.cast_nonneg _), ← Real.exp_nat_mul] at hh
    have heq : ((2 : ℕ) : ℝ) * (-c/2) = -c := by norm_num; ring
    simpa only [heq] using hh
  constructor
  · let ρ (m : ℕ) := upperTail (q-1) 1 (μ m)
    have hρ (m : ℕ) : 0 ≤ ρ m ∧ ρ m ≤ 1 := by
      have hb0 : 0 ≤ 1 - p m := sub_nonneg.mpr (hp m).2
      have hb1 : 1 - p m ≤ 1 := sub_le_self 1 (hp m).1
      exact upperTail_unit_interval (pow_nonneg hb0 _) (pow_le_one₀ hb0 hb1) _ _
    have hρ₀ : Tendsto ρ atTop (𝓝 0) := by
      have hh := h1.mul hsqrt.inv_tendsto_atTop
      rw [mul_zero] at hh
      refine hh.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
      have hs : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
      change Real.sqrt (m : ℝ) * ρ m * (Real.sqrt (m : ℝ))⁻¹ = ρ m
      field_simp
    have hf := mass_count_bad_limit q hε hρ₀ hρ h1
    refine hf.congr' (Eventually.of_forall (fun m ↦ ?_))
    simpa only [ρ,μ,keepAt,mul_assoc] using
      (fixed_powerset_sum (q := q) (m := m) (p m) (N m) 1
        (fun u ↦ bad (keepAt u m ((q : ℝ)*((q-1 : ℕ) : ℝ)*Real.exp (-c/2)) ε))).symm
  · have hf := binomial_pgf_limit q z h2
    simp only [← mul_assoc] at hf
    refine hf.congr' (Eventually.of_forall (fun m ↦ ?_))
    exact (fixed_pgf (q := q) (m := m) (p m) z (N m) 2).symm

end PEqualNP.Outside.L_lib_3363.FinalMargins

namespace PEqualNP.Outside.L_lib_3363.ExactBridge


open Finset Filter
open scoped BigOperators Topology
open PEqualNP.Outside.L_lib_3363.Explore
open PEqualNP.Outside.L_lib_3363.Band
open PEqualNP.Outside.L_lib_3363.Weights (anchorEligible eligible)
open PEqualNP.Outside.L_lib_3363.PinObservation (bad retain)

variable {q m : ℕ}

noncomputable def inputAnchors (q m : ℕ) : Anchors q m :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let U : Finset (Vertex q m) := univ
  let Q : Finset (Fin q) := univ
  let col : Vertex q m → Fin q := Prod.fst
  (U ×ˢ Q).filter (fun e ↦ col e.1 ≠ e.2)

noncomputable def inputEdges (q m : ℕ) : Edges q m :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let U : Finset (Vertex q m) := univ
  let col : Vertex q m → Fin q := Prod.fst
  (U ×ˢ U).filter (fun e ↦ col e.1 < col e.2)

noncomputable def inputMissing (a : Anchors q m) (h : Edges q m)
    (T : Finset (Vertex q m)) (x : Vertex q m) : Finset (Fin q) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let Q : Finset (Fin q) := univ
  let col : Vertex q m → Fin q := Prod.fst
  (Q.erase (col x)).filter (fun j ↦ (x,j) ∉ a ∧
    ¬ ∃ y ∈ T, col y = j ∧ ((x,y) ∈ h ∨ (y,x) ∈ h))

noncomputable def inputPin (a : Anchors q m) (h : Edges q m) (D : ℕ) : Finset (Vertex q m) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Nat.rec (motive := fun _ ↦ Finset (Vertex q m)) ∅
    (fun _ T ↦ T ∪ univ.filter (fun x ↦ inputMissing a h T x = ∅)) D

noncomputable def inputCount (M : Vertex q m → Finset (Fin q)) (k : ℕ) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (univ.filter (fun x ↦ k ≤ (M x).card)).card

theorem anchors_eq (q m : ℕ) : inputAnchors q m = anchorEligible q m := by
  ext a
  simp [inputAnchors,anchorEligible]

theorem edges_eq (q m : ℕ) : inputEdges q m = eligible q m := by
  ext e
  simp [inputEdges,eligible]

theorem missing_eq (a : Anchors q m) (h : Edges q m)
    (T : Finset (Vertex q m)) (x : Vertex q m) : inputMissing a h T x = missing a h T x := by
  ext j
  simp [inputMissing,linked]

theorem pin_eq (a : Anchors q m) (h : Edges q m) (D : ℕ) :
    inputPin a h D = pin a h D := by
  induction D with
  | zero => rfl
  | succ k ih =>
    unfold inputPin at ih ⊢
    dsimp only
    rw [ih]
    ext x
    simp only [mem_union,mem_filter,mem_univ,true_and,missing_eq,pin]

theorem count_eq (M : Vertex q m → Finset (Fin q)) (k : ℕ) :
    inputCount M k = hits M k := by
  unfold inputCount hits
  congr 1
  ext x
  simp

noncomputable def inputObs (q m D : ℕ) (p : ℝ) (f : ℕ → ℕ → ℝ) : ℝ :=
  let R := inputAnchors q m
  let E := inputEdges q m
  let wt := fun (prob : ℝ) (M l : ℕ) ↦ prob^l * (1-prob)^(M-l)
  R.powerset.sum (fun a ↦ wt p R.card a.card * E.powerset.sum (fun h ↦
    let T := inputPin a h D
    let count := fun k ↦ inputCount (inputMissing a h T) k
    wt p E.card h.card * f (count 1) (count 2)))

theorem inputObs_as_configs (q m D : ℕ) (p : ℝ) (f : ℕ → ℕ → ℝ) :
    inputObs q m D p f = ∑ ω : Config q m, weight p ω * f (actual ω D 1) (actual ω D 2) := by
  unfold inputObs
  have hfun (a : Anchors q m) (h : Edges q m) (T : Finset (Vertex q m)) :
      inputMissing a h T = missing a h T := funext (missing_eq a h T)
  simp only [anchors_eq,edges_eq,pin_eq,count_eq,hfun]
  exact observation_as_configs p D (fun T ↦ f (hits T 1) (hits T 2))

noncomputable def inputAccept (m : ℕ) (center ε z : ℝ) (u w : ℕ) : ℝ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if |(u : ℝ) / Real.sqrt (m : ℝ) - center| < ε then z^w else 0

theorem fixed_cap_limit (q D : ℕ) (p : ℕ → ℝ) (hp : ∀ m, 0 ≤ p m ∧ p m ≤ 1)
    (lo hi : ℕ → ℕ → ℕ) (h₀ : ∀ m, lo m 0 = 0) {center ε z limit : ℝ}
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1)
    (hSteps : ∀ i : StepCheck q D, Tendsto (fun m ↦ ∑ ω : Config q m,
      weight (p m) ω * bad (stepOK (lo m) (hi m) ω i)) atTop (𝓝 0))
    (hFinal : ∀ b : Bool, Tendsto (fun m ↦ ∑ ω : Config q m,
      weight (p m) ω * bad (keepAt (fixed ω (capFor (lo m) (hi m) b D) 1) m center ε))
      atTop (𝓝 0))
    (hPgf : ∀ b : Bool, Tendsto (fun m ↦ ∑ ω : Config q m,
      weight (p m) ω * z^(fixed ω (capFor (lo m) (hi m) b D) 2)) atTop (𝓝 limit)) :
    Tendsto (fun m ↦ inputObs q m D (p m) (inputAccept m center ε z)) atTop (𝓝 limit) := by
  classical
  refine (product_limit q D p hp lo hi h₀ hz₀ hz₁ hSteps hFinal hPgf).congr ?_
  intro m
  rw [inputObs_as_configs]
  refine sum_congr rfl fun ω _ ↦ ?_
  by_cases h : |(actual ω D 1 : ℝ) / Real.sqrt (m : ℝ) - center| < ε
  · simp [inputAccept,retain,keepAt,h]
  · simp [inputAccept,retain,keepAt,h]

end PEqualNP.Outside.L_lib_3363.ExactBridge

namespace PEqualNP.Outside.L_lib_3363.Result


open Finset Filter
open scoped BigOperators Topology
open PEqualNP.Outside.L_lib_3363.Band
open PEqualNP.Outside.L_lib_3363.StepMargins
open PEqualNP.Outside.L_lib_3363.ExactBridge
open PEqualNP.Outside.L_lib_3363.FixedCutoff (missProb)
open PEqualNP.Outside.L_lib_3363.PinObservation (bad)

theorem solved (q D : ℕ) (p : ℕ → ℝ) (hq : 3 ≤ q) (hD : 0 < D)
    (hp : ∀ m, 0 ≤ p m ∧ p m ≤ 1) {c : ℝ}
    (hw : Tendsto (fun m : ℕ ↦ 2 * Scale.intensity (q-1) (p m) m D - Real.log (m : ℝ))
      atTop (𝓝 c))
    {ε z : ℝ} (hε : 0 < ε) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    Tendsto (fun m ↦ inputObs q m D (p m)
      (inputAccept m ((q : ℝ)*((q-1 : ℕ) : ℝ)*Real.exp (-c/2)) ε z)) atTop
      (𝓝 (Real.exp ((q : ℝ)*((q-1).choose 2 : ℝ)*Real.exp (-c)*(z-1)))) := by
  let lo : ℕ → ℕ → ℕ := PEqualNP.Outside.L_lib_3363.PinCaps.cap (q-1) p (-1)
  let hi : ℕ → ℕ → ℕ := PEqualNP.Outside.L_lib_3363.PinCaps.cap (q-1) p 1
  have hr : 0 < q-1 := by omega
  have hlevel : 0 < Scale.level (q-1) D := by
    simpa [Scale.level] using Scale.level_strictMono hr hD
  have hpoly l := Scale.p_log_pow (a := Scale.level (q-1) D)
    (b := Scale.level (q-1) (D+1)) hlevel (fun m ↦ (hp m).1) (by
      simpa only [Scale.intensity,← mul_assoc] using hw) l
  have hp0 : Tendsto p atTop (𝓝 0) := by
    simpa only [pow_zero,mul_one] using hpoly 0
  have hplog : Tendsto (fun m : ℕ ↦ p m * Real.log (m : ℝ)) atTop (𝓝 0) := by
    simpa only [pow_one] using hpoly 1
  have hTerminal (k : ℝ) := FinalMargins.terminal_limits q hp hp0 hplog
    (PEqualNP.Outside.L_lib_3363.PinCaps.cap_eventually_le_index hr hD hp hw (t := D) le_rfl k) hε z
    (PEqualNP.Outside.L_lib_3363.PinCaps.cap_window hr hD hp hw k)
  have hs : ∀ i : StepCheck q D, Tendsto (fun m ↦ ∑ ω : Config q m,
      weight (p m) ω * bad (stepOK (lo m) (hi m) ω i)) atTop (𝓝 0) := by
    rintro ⟨⟨t,j⟩,b⟩
    cases b
    · refine (PEqualNP.Outside.L_lib_3363.PinCaps.cap_step_limit hr hD hp hw t.isLt (σ := -1) (.inr rfl)).congr ?_
      intro m
      rw [step_bad_mass (p m) (lo m) (hi m) ((t,j),false)]
      simp [lo,hi,capFor,validStep,activationProb,PEqualNP.Outside.L_lib_3363.PinCaps.rate,missProb]
    · refine (PEqualNP.Outside.L_lib_3363.PinCaps.cap_step_limit hr hD hp hw t.isLt (σ := 1) (.inl rfl)).congr ?_
      intro m
      rw [step_bad_mass (p m) (lo m) (hi m) ((t,j),true)]
      simp [lo,hi,capFor,validStep,activationProb,PEqualNP.Outside.L_lib_3363.PinCaps.rate,missProb]
  apply fixed_cap_limit q D p hp lo hi (PEqualNP.Outside.L_lib_3363.PinCaps.cap_zero (q-1) p (-1)) hz₀ hz₁ hs
  · intro b
    cases b
    · simpa only [capFor,lo,Bool.false_eq_true,ite_false] using (hTerminal (-1)).1
    · simpa only [capFor,hi,ite_true] using (hTerminal 1).1
  · intro b
    cases b
    · simpa only [capFor,lo,Bool.false_eq_true,ite_false] using (hTerminal (-1)).2
    · simpa only [capFor,hi,ite_true] using (hTerminal 1).2

end PEqualNP.Outside.L_lib_3363.Result

open Filter Topology
open PEqualNP.Outside.L_lib_3363 in
theorem PEqualNP.Outside.L_lib_3363 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q d : Nat, 3 ≤ q → 2 ≤ d → ∀ p : Nat → ℝ, (∀ m, 0 ≤ p m ∧ p m ≤ 1) →
  let S := fun (k : Nat) => (Finset.range k).sum (fun j => (q-1)^j)
  let obs := fun (m : Nat) (f : Nat → Nat → ℝ) =>
    let V := Fin q × Fin m
    let U := (Finset.univ : Finset V)
    let Q := (Finset.univ : Finset (Fin q))
    let col : V → Fin q := Prod.fst
    let R := (U ×ˢ Q).filter (fun e => col e.1 ≠ e.2)
    let E := (U ×ˢ U).filter (fun e => col e.1 < col e.2)
    let missing := fun (a : Finset (V × Fin q)) (h : Finset (V × V)) (T : Finset V) (x : V) =>
      (Q.erase (col x)).filter (fun j => (x,j) ∉ a ∧
        ¬ ∃ y ∈ T, col y = j ∧ ((x,y) ∈ h ∨ (y,x) ∈ h))
    let pins := fun (a : Finset (V × Fin q)) (h : Finset (V × V)) (k : Nat) =>
      Nat.rec (motive := fun _ => Finset V) (∅ : Finset V)
        (fun _ T => T ∪ U.filter (fun x => missing a h T x = ∅)) k
    let wt := fun (prob : ℝ) (M l : Nat) => prob^l * (1-prob)^(M-l)
    R.powerset.sum (fun a => wt (p m) R.card a.card * E.powerset.sum (fun h =>
      let T := pins a h (d-1)
      let count := fun (k : Nat) => (U.filter (fun x => k ≤ (missing a h T x).card)).card
      wt (p m) E.card h.card * f (count 1) (count 2)))
  ∀ c : ℝ, Filter.Tendsto (fun m : Nat =>
    2 * (m : ℝ)^(S (d-1)) * (p m)^(S d) - Real.log (m : ℝ)) Filter.atTop (nhds c) →
    ∀ ε : ℝ, 0 < ε → ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      Filter.Tendsto (fun m : Nat => obs m (fun u w =>
        if |(u : ℝ) / Real.sqrt (m : ℝ) - (q : ℝ)*((q : ℝ)-1)*Real.exp (-c/2)| < ε
        then z^w else 0)) Filter.atTop
          (nhds (Real.exp ((q : ℝ) * (Nat.choose (q-1) 2 : ℝ) * Real.exp (-c) * (z-1))))) := by
  intro q d hq hd p hp
  dsimp only
  intro c hc ε hε z hz₀ hz₁
  have hD : 0 < d-1 := by omega
  have hd' : d-1+1 = d := by omega
  have hw : Tendsto (fun m : ℕ ↦ 2 * Scale.intensity (q-1) (p m) m (d-1) -
      Real.log (m : ℝ)) atTop (𝓝 c) := by
    simpa only [Scale.intensity,Scale.level,hd',← mul_assoc] using hc
  have sol := Result.solved q (d-1) p hq hD hp hw hε hz₀ hz₁
  have hcast : ((q-1 : ℕ) : ℝ) = (q : ℝ)-1 := Nat.cast_sub (by omega)
  rw [hcast] at sol
  exact sol
