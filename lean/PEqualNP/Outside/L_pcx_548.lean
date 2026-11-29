import PEqualNP.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Stirling

namespace PEqualNP.Outside.L_pcx_548_aux

open scoped BigOperators

noncomputable def cfilter {α : Type*} (q : α → Prop) (s : Finset α) : Finset α :=
  @Finset.filter α q (fun x => Classical.propDecidable (q x)) s

lemma mem_cfilter {α : Type*} {q : α → Prop} {s : Finset α} {x : α} :
    x ∈ cfilter q s ↔ x ∈ s ∧ q x := by
  unfold cfilter
  exact @Finset.mem_filter α q (fun y => Classical.propDecidable (q y)) s x

lemma cfilter_subset {α : Type*} (q : α → Prop) (s : Finset α) :
    cfilter q s ⊆ s := by
  unfold cfilter
  exact @Finset.filter_subset α q (fun y => Classical.propDecidable (q y)) s

lemma sum_div_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    s.sum f / c = s.sum (fun x => f x / c) := by
  simp_rw [div_eq_mul_inv, Finset.sum_mul]

lemma choose_mul_succ_eq (N k : Nat) (hk : k < N) :
    (k + 1) * N.choose (k + 1) = (N - k) * N.choose k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_of_lt hk)
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt hk)
  have hf1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  have hf2 : (N - k).factorial = (N - k) * (N - (k + 1)).factorial := by
    have heq : N - k = (N - (k + 1)) + 1 := by omega
    rw [heq, Nat.factorial_succ]
  rw [hf1] at h1
  rw [hf2] at h2
  have hpos : 0 < k.factorial * (N - (k + 1)).factorial :=
    Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (N - (k + 1)))
  have hmul : (k + 1) * N.choose (k + 1) * (k.factorial * (N - (k + 1)).factorial) =
      (N - k) * N.choose k * (k.factorial * (N - (k + 1)).factorial) := by
    have hl : (k + 1) * N.choose (k + 1) * (k.factorial * (N - (k + 1)).factorial) =
        N.choose (k + 1) * ((k + 1) * k.factorial) * (N - (k + 1)).factorial := by ring
    have hr : (N - k) * N.choose k * (k.factorial * (N - (k + 1)).factorial) =
        N.choose k * k.factorial * ((N - k) * (N - (k + 1)).factorial) := by ring
    rw [hl, hr, h1, h2]
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

lemma choose_le_central (N k : Nat) : N.choose k ≤ N.choose (N / 2) := by
  have hup : ∀ a b, a ≤ b → b ≤ N / 2 → N.choose a ≤ N.choose b := by
    intro a b hab hb
    induction hab with
    | refl => exact Nat.le_refl _
    | @step m _ ih =>
      have h1 := ih (by omega)
      have heq := choose_mul_succ_eq N m (by omega)
      have h2 : N.choose m ≤ N.choose (m + 1) := by
        apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos m)
        rw [heq]
        exact Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_trans h1 h2
  have hdn : ∀ a b, N / 2 ≤ a → a ≤ b → N.choose b ≤ N.choose a := by
    intro a b ha hab
    induction hab with
    | refl => exact Nat.le_refl _
    | @step m hbm ih =>
      have hm : N / 2 ≤ m := Nat.le_trans ha hbm
      have h2 : N.choose (m + 1) ≤ N.choose m := by
        by_cases hlt : m < N
        · have heq := choose_mul_succ_eq N m hlt
          apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos m)
          rw [heq]
          exact Nat.mul_le_mul_right _ (by omega)
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          exact Nat.zero_le _
      exact Nat.le_trans h2 ih
  by_cases hk : k ≤ N / 2
  · exact hup k (N / 2) hk (Nat.le_refl _)
  · exact hdn (N / 2) k (Nat.le_refl _) (by omega)

lemma choose_half_mono_le {a b : Nat} (h : a ≤ b) :
    a.choose (a / 2) ≤ b.choose (b / 2) := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    have hstep : m.choose (m / 2) ≤ (m + 1).choose ((m + 1) / 2) := by
      by_cases hpar : m % 2 = 0
      · have hdiv : (m + 1) / 2 = m / 2 := by omega
        rw [hdiv]
        cases hk : m / 2 with
        | zero => simp
        | succ r =>
          rw [Nat.choose_succ_succ]
          exact Nat.le_add_left _ _
      · have hdiv : (m + 1) / 2 = m / 2 + 1 := by omega
        rw [hdiv, Nat.choose_succ_succ]
        exact Nat.le_add_right _ _
    exact Nat.le_trans ih hstep

lemma wallis_central_eq (m : Nat) :
    (∏ i ∈ Finset.range m, ((2 * (i : ℝ) + 2) / (2 * (i : ℝ) + 1) *
      ((2 * (i : ℝ) + 2) / (2 * (i : ℝ) + 3)))) *
    (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) ^ 2 * (2 * (m : ℝ) + 1) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ]
    have hch : (((2 * (m + 1)).choose (m + 1) : ℝ)) =
        (((2 * m + 1 : Nat) : ℝ) * 2 / ((m + 1 : Nat) : ℝ)) * (((2 * m).choose m : ℝ)) := by
      have h1 : (m + 1) * (2 * (m + 1)).choose (m + 1) = (2 * m + 1) * 2 * (2 * m).choose m := by
        have hstep1 := choose_mul_succ_eq (2 * m + 2) m (by omega)
        have hstep2 : (2 * m + 2).choose m * (m + 2) = (2 * m + 1).choose m * (2 * m + 2) := by
          have ha := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m + 2)
          have hb := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m + 1)
          have hf1 : (2 * m + 2).factorial = (2 * m + 2) * (2 * m + 1).factorial :=
            Nat.factorial_succ (2 * m + 1)
          have hf2 : (2 * m + 2 - m).factorial = (m + 2) * (2 * m + 1 - m).factorial := by
            have e1 : 2 * m + 2 - m = (m + 1) + 1 := by omega
            have e2 : 2 * m + 1 - m = m + 1 := by omega
            rw [e1, e2, Nat.factorial_succ]
          rw [hf1, hf2] at ha
          have hpos : 0 < m.factorial * (2 * m + 1 - m).factorial :=
            Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos _)
          apply Nat.eq_of_mul_eq_mul_right hpos
          have hl : (2 * m + 2).choose m * (m + 2) * (m.factorial * (2 * m + 1 - m).factorial) =
              (2 * m + 2).choose m * m.factorial * ((m + 2) * (2 * m + 1 - m).factorial) := by ring
          have hr : (2 * m + 1).choose m * (2 * m + 2) * (m.factorial * (2 * m + 1 - m).factorial) =
              (2 * m + 2) * ((2 * m + 1).choose m * m.factorial * (2 * m + 1 - m).factorial) := by ring
          rw [hl, hr, ha, hb]
        have hstep3 : (2 * m + 1).choose m * (m + 1) = (2 * m).choose m * (2 * m + 1) := by
          have ha := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m + 1)
          have hb := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
          have hf1 : (2 * m + 1).factorial = (2 * m + 1) * (2 * m).factorial :=
            Nat.factorial_succ (2 * m)
          have hf2 : (2 * m + 1 - m).factorial = (m + 1) * (2 * m - m).factorial := by
            have e1 : 2 * m + 1 - m = m + 1 := by omega
            have e2 : 2 * m - m = m := by omega
            rw [e1, e2, Nat.factorial_succ]
          rw [hf1, hf2] at ha
          have hpos : 0 < m.factorial * (2 * m - m).factorial :=
            Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos _)
          apply Nat.eq_of_mul_eq_mul_right hpos
          have hl : (2 * m + 1).choose m * (m + 1) * (m.factorial * (2 * m - m).factorial) =
              (2 * m + 1).choose m * m.factorial * ((m + 1) * (2 * m - m).factorial) := by ring
          have hr : (2 * m).choose m * (2 * m + 1) * (m.factorial * (2 * m - m).factorial) =
              (2 * m + 1) * ((2 * m).choose m * m.factorial * (2 * m - m).factorial) := by ring
          rw [hl, hr, ha, hb]
        have heq2 : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [heq2]
        have hmul : (m + 1) * (2 * m + 2).choose (m + 1) * (m + 1) =
            (2 * m + 1) * 2 * (2 * m).choose m * (m + 1) := by
          have h2m : 2 * m + 2 - m = m + 2 := by omega
          rw [h2m] at hstep1
          calc
            (m + 1) * (2 * m + 2).choose (m + 1) * (m + 1)
              = (2 * m + 2).choose m * (m + 2) * (m + 1) := by rw [hstep1]; ring
            _ = (2 * m + 1).choose m * (2 * m + 2) * (m + 1) := by rw [hstep2]
            _ = (2 * m + 1).choose m * (m + 1) * (2 * m + 2) := by ring
            _ = (2 * m).choose m * (2 * m + 1) * (2 * m + 2) := by rw [hstep3]
            _ = (2 * m + 1) * 2 * (2 * m).choose m * (m + 1) := by ring
        exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) hmul
      have h1r : ((m + 1 : Nat) : ℝ) * (((2 * (m + 1)).choose (m + 1) : ℝ)) =
          ((2 * m + 1 : Nat) : ℝ) * 2 * (((2 * m).choose m : ℝ)) := by exact_mod_cast h1
      have hne : ((m + 1 : Nat) : ℝ) ≠ 0 := by positivity
      rw [div_mul_eq_mul_div]
      exact eq_div_of_mul_eq hne (by linarith)
    rw [hch, pow_succ]
    have hne1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have hne2 : ((m + 1 : Nat) : ℝ) ≠ 0 := by positivity
    have hne3 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
    have hne4 : (4 : ℝ) ^ m ≠ 0 := by positivity
    have hc1 : ((2 * m + 1 : Nat) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
    have hc2 : ((m + 1 : Nat) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hc3 : ((m + 1 : Nat) : ℝ) * 2 + 1 = 2 * (m : ℝ) + 3 := by push_cast; ring
    calc
      (∏ i ∈ Finset.range m, ((2 * (i : ℝ) + 2) / (2 * (i : ℝ) + 1) *
            ((2 * (i : ℝ) + 2) / (2 * (i : ℝ) + 3)))) *
          ((2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 1) * ((2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 3))) *
          (((2 * m + 1 : Nat) : ℝ) * 2 / ((m + 1 : Nat) : ℝ) * ((2 * m).choose m : ℝ) /
            ((4 : ℝ) ^ m * 4)) ^ 2 * (2 * ((m + 1 : Nat) : ℝ) + 1)
        = (∏ i ∈ Finset.range m, ((2 * (i : ℝ) + 2) / (2 * (i : ℝ) + 1) *
            ((2 * (i : ℝ) + 2) / (2 * (i : ℝ) + 3)))) *
          (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) ^ 2 * (2 * (m : ℝ) + 1) := by
            rw [hc1, hc2]
            field_simp [hne1, hne3, hne4]
            ring
      _ = 1 := ih

lemma wallis_central_tendsto :
    Filter.Tendsto (fun m : Nat => Real.sqrt (2 * (m : ℝ) + 1) *
        (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m))
      Filter.atTop (nhds (Real.sqrt (2 / Real.pi))) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsq : Filter.Tendsto (fun m : Nat =>
      (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) ^ 2 * (2 * (m : ℝ) + 1))
      Filter.atTop (nhds (2 / Real.pi)) := by
    have hinv := Real.tendsto_prod_pi_div_two.inv₀ (by positivity : Real.pi / 2 ≠ 0)
    have heq : (Real.pi / 2)⁻¹ = 2 / Real.pi := by field_simp [ne_of_gt hpi]
    rw [heq] at hinv
    refine hinv.congr (fun m => ?_)
    have h1 := wallis_central_eq m
    have hprod_ne : (∏ i ∈ Finset.range m, ((2 * (i : ℝ) + 2) / (2 * (i : ℝ) + 1) *
        ((2 * (i : ℝ) + 2) / (2 * (i : ℝ) + 3)))) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      positivity
    have heq' : (∏ i ∈ Finset.range m, ((2 * (i : ℝ) + 2) / (2 * (i : ℝ) + 1) *
        ((2 * (i : ℝ) + 2) / (2 * (i : ℝ) + 3)))) *
        ((((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) ^ 2 * (2 * (m : ℝ) + 1)) = 1 := by
      linarith [h1]
    exact (eq_inv_of_mul_eq_one_right heq').symm
  have hsqrt := hsq.sqrt
  refine hsqrt.congr (fun m => ?_)
  have hnn1 : 0 ≤ (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) := by positivity
  have hnn2 : 0 ≤ (2 * (m : ℝ) + 1) := by positivity
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn1, mul_comm]

lemma central_binom_ratio_asymp :
    Filter.Tendsto (fun k : Nat => Real.sqrt (k : ℝ) * ((k.choose (k / 2) : ℝ) / (2 : ℝ) ^ k))
      Filter.atTop (nhds (Real.sqrt (2 / Real.pi))) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hratio : Filter.Tendsto (fun m : Nat => Real.sqrt ((2 * m : Nat) : ℝ) /
      Real.sqrt (2 * (m : ℝ) + 1)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun m : Nat => (2 * (m : ℝ)) / (2 * (m : ℝ) + 1))
        Filter.atTop (nhds 1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N + 1, fun m hm => ?_⟩
      rw [Real.dist_eq]
      have hpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
      have hdiff : (2 * (m : ℝ)) / (2 * (m : ℝ) + 1) - 1 = - 1 / (2 * (m : ℝ) + 1) := by
        field_simp [ne_of_gt hpos]; ring
      rw [hdiff, abs_div, abs_neg, abs_one, abs_of_pos hpos, div_lt_iff₀ hpos]
      have hm_r : (N : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
      have h1e : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      nlinarith
    have hs := h1.sqrt
    rw [Real.sqrt_one] at hs
    refine hs.congr (fun m => ?_)
    rw [Real.sqrt_div (by positivity)]
    push_cast
    rfl
  have heven : Filter.Tendsto (fun m : Nat => Real.sqrt ((2 * m : Nat) : ℝ) *
      (((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m))) Filter.atTop (nhds (Real.sqrt (2 / Real.pi))) := by
    have hmul := hratio.mul wallis_central_tendsto
    rw [one_mul] at hmul
    refine hmul.congr (fun m => ?_)
    have h4 : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
    have hne : Real.sqrt (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    rw [h4]
    field_simp [hne]
  have hodd : Filter.Tendsto (fun m : Nat => Real.sqrt ((2 * m + 1 : Nat) : ℝ) *
      (((2 * m + 1).choose m : ℝ) / (2 : ℝ) ^ (2 * m + 1)))
      Filter.atTop (nhds (Real.sqrt (2 / Real.pi))) := by
    have hch : ∀ m : Nat, (((2 * m + 1).choose m : ℝ) / (2 : ℝ) ^ (2 * m + 1)) =
        ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) := by
      intro m
      have hnat : (2 * m + 1).choose m * (m + 1) = (2 * m).choose m * (2 * m + 1) := by
        have ha := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m + 1)
        have hb := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
        have hf1 : (2 * m + 1).factorial = (2 * m + 1) * (2 * m).factorial :=
          Nat.factorial_succ (2 * m)
        have hf2 : (2 * m + 1 - m).factorial = (m + 1) * (2 * m - m).factorial := by
          have e1 : 2 * m + 1 - m = m + 1 := by omega
          have e2 : 2 * m - m = m := by omega
          rw [e1, e2, Nat.factorial_succ]
        rw [hf1, hf2] at ha
        have hpos : 0 < m.factorial * (2 * m - m).factorial :=
          Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos _)
        apply Nat.eq_of_mul_eq_mul_right hpos
        have hl : (2 * m + 1).choose m * (m + 1) * (m.factorial * (2 * m - m).factorial) =
            (2 * m + 1).choose m * m.factorial * ((m + 1) * (2 * m - m).factorial) := by ring
        have hr : (2 * m).choose m * (2 * m + 1) * (m.factorial * (2 * m - m).factorial) =
            (2 * m + 1) * ((2 * m).choose m * m.factorial * (2 * m - m).factorial) := by ring
        rw [hl, hr, ha, hb]
      have hreal : ((2 * m + 1).choose m : ℝ) * ((m : ℝ) + 1) =
          ((2 * m).choose m : ℝ) * (2 * (m : ℝ) + 1) := by exact_mod_cast hnat
      have h2p : (2 : ℝ) ^ (2 * m + 1) = 2 * (4 : ℝ) ^ m := by
        rw [pow_succ, pow_mul]; norm_num; ring
      rw [h2p]
      have hne1 : (4 : ℝ) ^ m ≠ 0 := by positivity
      have hne2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hne1, hne2]
      linarith
    have hfac : Filter.Tendsto (fun m : Nat => (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2))
        Filter.atTop (nhds 1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N + 1, fun m hm => ?_⟩
      rw [Real.dist_eq]
      have hpos : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
      have hdiff : (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) - 1 = - 1 / (2 * (m : ℝ) + 2) := by
        field_simp [ne_of_gt hpos]; ring
      rw [hdiff, abs_div, abs_neg, abs_one, abs_of_pos hpos, div_lt_iff₀ hpos]
      have hm_r : (N : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
      have h1e : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      nlinarith
    have hmul := hfac.mul wallis_central_tendsto
    rw [one_mul] at hmul
    refine hmul.congr (fun m => ?_)
    rw [hch m]
    have hc : ((2 * m + 1 : Nat) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
    rw [hc]
    ring
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := heven ε hε
  obtain ⟨N2, hN2⟩ := hodd ε hε
  refine ⟨2 * max N1 N2 + 2, fun k hk => ?_⟩
  by_cases hpar : k % 2 = 0
  · set m := k / 2
    have hkm : k = 2 * m := by omega
    have hm1 : N1 ≤ m := by omega
    have h := hN1 m hm1
    have hdiv : (2 * m) / 2 = m := by omega
    simpa [hkm, hdiv] using h
  · set m := k / 2
    have hkm : k = 2 * m + 1 := by omega
    have hm2 : N2 ≤ m := by omega
    have h := hN2 m hm2
    have hdiv : (2 * m + 1) / 2 = m := by omega
    simpa [hkm, hdiv] using h

def Wbal (n : Nat) : Nat :=
  (n / 2).factorial * (n - n / 2).factorial * (n - n / 2).choose ((n - n / 2) / 2)

lemma Wbal_asymp :
    Filter.Tendsto (fun n : Nat => (2 : ℝ) ^ (n / 2) * (Wbal n : ℝ) / (n.factorial : ℝ))
      Filter.atTop (nhds (Real.sqrt 2)) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hnum := central_binom_ratio_asymp
  have heven : Filter.Tendsto (fun q : Nat =>
      (2 : ℝ) ^ ((2 * q) / 2) * (Wbal (2 * q) : ℝ) / ((2 * q).factorial : ℝ))
      Filter.atTop (nhds (Real.sqrt 2)) := by
    have htop : Filter.Tendsto (fun q : Nat =>
        Real.sqrt (q : ℝ) * ((q.choose (q / 2) : ℝ) / (2 : ℝ) ^ q))
        Filter.atTop (nhds (Real.sqrt (2 / Real.pi))) := hnum
    have hbot : Filter.Tendsto (fun q : Nat =>
        Real.sqrt (q : ℝ) * (((2 * q).choose q : ℝ) / (4 : ℝ) ^ q))
        Filter.atTop (nhds (Real.sqrt (1 / Real.pi))) := by
      have h2 : Filter.Tendsto (fun q : Nat =>
          (1 / Real.sqrt 2) * (Real.sqrt ((2 * q : Nat) : ℝ) * (((2 * q).choose q : ℝ) / (2 : ℝ) ^ (2 * q))))
          Filter.atTop (nhds ((1 / Real.sqrt 2) * Real.sqrt (2 / Real.pi))) := by
        have hc : Filter.Tendsto (fun q : Nat => 2 * q) Filter.atTop Filter.atTop := by
          rw [Filter.tendsto_atTop_atTop]
          intro b
          exact ⟨b, fun q hq => by omega⟩
        have hcomp := hnum.comp hc
        have hcomp' : Filter.Tendsto (fun q : Nat =>
            Real.sqrt ((2 * q : Nat) : ℝ) * (((2 * q).choose q : ℝ) / (2 : ℝ) ^ (2 * q)))
            Filter.atTop (nhds (Real.sqrt (2 / Real.pi))) := by
          refine hcomp.congr (fun q => ?_)
          have : (2 * q) / 2 = q := by omega
          simp [this]
        exact hcomp'.const_mul (1 / Real.sqrt 2)
      have hl : (1 / Real.sqrt 2) * Real.sqrt (2 / Real.pi) = Real.sqrt (1 / Real.pi) := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one]
        have hne : Real.sqrt 2 ≠ 0 := by positivity
        field_simp [hne]
      rw [hl] at h2
      refine h2.congr (fun q => ?_)
      have h4 : (2 : ℝ) ^ (2 * q) = (4 : ℝ) ^ q := by rw [pow_mul]; norm_num
      have hsq : Real.sqrt ((2 * q : Nat) : ℝ) = Real.sqrt 2 * Real.sqrt (q : ℝ) := by
        push_cast; exact Real.sqrt_mul (by norm_num) (q : ℝ)
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      rw [h4, hsq]
      field_simp [hne]
    have hdiv := htop.div hbot (by positivity)
    have hlim : Real.sqrt (2 / Real.pi) / Real.sqrt (1 / Real.pi) = Real.sqrt 2 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one]
      have hne : Real.sqrt Real.pi ≠ 0 := by positivity
      field_simp [hne]
    rw [hlim] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with q hq
    have hdiv2 : (2 * q) / 2 = q := by omega
    have hsub2 : 2 * q - q = q := by omega
    have hfac : ((2 * q).factorial : ℝ) =
        ((2 * q).choose q : ℝ) * (q.factorial : ℝ) * (q.factorial : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : q ≤ 2 * q)
      rw [hsub2] at hnat
      exact_mod_cast hnat.symm
    have hne1 : Real.sqrt (q : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      positivity
    have hne2 : ((2 * q).choose q : ℝ) ≠ 0 := by
      have : 0 < (2 * q).choose q := Nat.choose_pos (by omega)
      positivity
    have hne3 : (q.factorial : ℝ) ≠ 0 := by
      have : 0 < q.factorial := Nat.factorial_pos q
      positivity
    have hne4 : (2 : ℝ) ^ q ≠ 0 := by positivity
    have h4 : (4 : ℝ) ^ q = (2 : ℝ) ^ q * (2 : ℝ) ^ q := by rw [← mul_pow]; norm_num
    unfold Wbal
    dsimp only [Pi.div_apply]
    rw [hdiv2, hsub2, hfac, h4]
    push_cast
    field_simp [hne1, hne2, hne3, hne4]
  have hodd : Filter.Tendsto (fun q : Nat =>
      (2 : ℝ) ^ ((2 * q + 1) / 2) * (Wbal (2 * q + 1) : ℝ) / ((2 * q + 1).factorial : ℝ))
      Filter.atTop (nhds (Real.sqrt 2)) := by
    have hshift : Filter.Tendsto (fun q : Nat =>
        (2 : ℝ) ^ ((2 * (q + 1)) / 2) * (Wbal (2 * (q + 1)) : ℝ) / ((2 * (q + 1)).factorial : ℝ))
        Filter.atTop (nhds (Real.sqrt 2)) :=
      heven.comp (Filter.tendsto_add_atTop_nat 1)
    refine hshift.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with q _
    have h1 : (2 * q + 1) / 2 = q := by omega
    have h2 : 2 * q + 1 - q = q + 1 := by omega
    have h3 : (2 * (q + 1)) / 2 = q + 1 := by omega
    have h4 : 2 * (q + 1) - (q + 1) = q + 1 := by omega
    unfold Wbal
    rw [h1, h2, h3, h4]
    have hfac1 : ((2 * (q + 1)).factorial : ℝ) =
        (2 * (q : ℝ) + 2) * ((2 * q + 1).factorial : ℝ) := by
      have heq : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
      rw [heq, Nat.factorial_succ]
      push_cast; ring
    have hfac2 : ((q + 1).factorial : ℝ) = ((q : ℝ) + 1) * (q.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    push_cast
    rw [hfac1, hfac2, pow_succ]
    have hne1 : ((2 * q + 1).factorial : ℝ) ≠ 0 := by
      have := Nat.factorial_pos (2 * q + 1); positivity
    have hne2 : (2 * (q : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hne1, hne2]
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := heven ε hε
  obtain ⟨N2, hN2⟩ := hodd ε hε
  refine ⟨2 * max N1 N2 + 2, fun n hn => ?_⟩
  by_cases hpar : n % 2 = 0
  · set q := n / 2
    have hnq : n = 2 * q := by omega
    have hdiv : (2 * q) / 2 = q := by omega
    simpa [hnq, hdiv] using hN1 q (by omega)
  · set q := n / 2
    have hnq : n = 2 * q + 1 := by omega
    have hdiv : (2 * q + 1) / 2 = q := by omega
    simpa [hnq, hdiv] using hN2 q (by omega)

lemma sperner_bound {α : Type*} [Fintype α] [DecidableEq α]
    (U : Finset α) (𝒜 : Finset (Finset α))
    (hsub : ∀ A ∈ 𝒜, A ⊆ U)
    (hanti : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ⊆ B → A = B) :
    𝒜.card ≤ U.card.choose (U.card / 2) := by
  set c := U.card
  let e : Fin c ≃ {x : α // x ∈ U} := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let img : Finset (Finset (Fin c)) :=
    𝒜.image (fun A => (Finset.univ : Finset (Fin c)).filter (fun k => (e k).1 ∈ A))
  have hinj : Set.InjOn (fun A : Finset α =>
      (Finset.univ : Finset (Fin c)).filter (fun k => (e k).1 ∈ A)) (𝒜 : Set (Finset α)) := by
    intro A1 hA1 A2 hA2 heq
    ext x
    by_cases hx : x ∈ U
    · have hk : e.symm ⟨x, hx⟩ ∈ (Finset.univ : Finset (Fin c)).filter (fun k => (e k).1 ∈ A1) ↔
          e.symm ⟨x, hx⟩ ∈ (Finset.univ : Finset (Fin c)).filter (fun k => (e k).1 ∈ A2) := by
        dsimp only at heq
        rw [heq]
      simpa using hk
    · constructor
      · intro hm; exact False.elim (hx (hsub A1 hA1 hm))
      · intro hm; exact False.elim (hx (hsub A2 hA2 hm))
  have himg_anti : ∀ X ∈ img, ∀ Y ∈ img, X ⊆ Y → X = Y := by
    intro X hX Y hY hXY
    simp only [img, Finset.mem_image] at hX hY
    rcases hX with ⟨A, hA, rfl⟩
    rcases hY with ⟨B, hB, rfl⟩
    have hAB : A ⊆ B := by
      intro x hx
      have hxU : x ∈ U := hsub A hA hx
      have hmem : e.symm ⟨x, hxU⟩ ∈ (Finset.univ : Finset (Fin c)).filter (fun k => (e k).1 ∈ A) := by
        simpa using hx
      have hmemB := hXY hmem
      simpa using hmemB
    rw [hanti A hA B hB hAB]
  have hcard_eq : 𝒜.card = img.card := (Finset.card_image_of_injOn hinj).symm
  rw [hcard_eq]
  let pref : Equiv.Perm (Fin c) → Nat → Finset (Fin c) :=
    fun π k => (Finset.univ : Finset (Fin c)).filter (fun i => (π.symm i).val < k)
  let hit : Finset (Fin c) → Finset (Equiv.Perm (Fin c)) :=
    fun X => (Finset.univ : Finset (Equiv.Perm (Fin c))).filter (fun π => pref π X.card = X)
  have hdisj : Set.PairwiseDisjoint (img : Set (Finset (Fin c))) hit := by
    intro X hX Y hY hne
    change Disjoint (hit X) (hit Y)
    rw [Finset.disjoint_left]
    intro π hπX hπY
    have h1 : pref π X.card = X := (Finset.mem_filter.mp hπX).2
    have h2 : pref π Y.card = Y := (Finset.mem_filter.mp hπY).2
    rcases le_total X.card Y.card with hle | hle
    · have hXY : X ⊆ Y := by
        rw [← h1, ← h2]
        intro i hi
        simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        omega
      exact hne (himg_anti X hX Y hY hXY)
    · have hYX : Y ⊆ X := by
        rw [← h1, ← h2]
        intro i hi
        simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        omega
      exact hne (himg_anti Y hY X hX hYX).symm
  have hhit_card : ∀ X : Finset (Fin c),
      (hit X).card = X.card.factorial * (c - X.card).factorial := by
    intro X
    set k := X.card
    have hkc : k ≤ c := by
      have := Finset.card_le_univ X
      simpa [k] using this
    let K0 := (Finset.univ : Finset (Fin c)).filter (fun i : Fin c => i.val < k)
    have hK0_card : K0.card = k := by
      have hbij : K0.card = (Finset.univ : Finset (Fin k)).card := by
        symm
        apply Finset.card_bij (fun x _ => (⟨x.val, by omega⟩ : Fin c))
        · intro x _; simp [K0, x.isLt]
        · intro x1 _ x2 _ heq; exact Fin.ext (congrArg (Fin.val : Fin c → Nat) heq)
        · intro i hi
          simp only [K0, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hXcomp : (Finset.univ.filter (fun i : Fin c => i ∉ X)).card = c - k := by
      have hd : Disjoint X (Finset.univ.filter (fun i : Fin c => i ∉ X)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_filter.mp hx2).2 hx1
      have hu : X ∪ Finset.univ.filter (fun i : Fin c => i ∉ X) = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hs := Finset.card_union_of_disjoint hd
      rw [hu, Finset.card_univ, Fintype.card_fin] at hs
      omega
    have hK0comp : (Finset.univ.filter (fun i : Fin c => i ∉ K0)).card = c - k := by
      have hd : Disjoint K0 (Finset.univ.filter (fun i : Fin c => i ∉ K0)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_filter.mp hx2).2 hx1
      have hu : K0 ∪ Finset.univ.filter (fun i : Fin c => i ∉ K0) = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hs := Finset.card_union_of_disjoint hd
      rw [hu, Finset.card_univ, Fintype.card_fin, hK0_card] at hs
      omega
    let eH : {π : Equiv.Perm (Fin c) // π ∈ hit X} ≃
        ({i : Fin c // i ∈ X} ≃ {j : Fin c // j ∈ K0}) ×
        ({i : Fin c // i ∉ X} ≃ {j : Fin c // j ∉ K0}) :=
      { toFun := fun ⟨π, hπ⟩ =>
          have hiff : ∀ i : Fin c, π.symm i ∈ K0 ↔ i ∈ X := by
            intro i
            have hm : pref π k = X := (Finset.mem_filter.mp hπ).2
            have h1 : i ∈ pref π k ↔ i ∈ X := by rw [hm]
            simpa [pref, K0] using h1
          have hiff2 : ∀ j : Fin c, π j ∈ X ↔ j ∈ K0 := by
            intro j
            simpa using (hiff (π j)).symm
          ({ toFun := fun x => ⟨π.symm x.1, (hiff x.1).mpr x.2⟩
             invFun := fun y => ⟨π y.1, (hiff2 y.1).mpr y.2⟩
             left_inv := fun x => Subtype.ext (π.apply_symm_apply x.1)
             right_inv := fun y => Subtype.ext (π.symm_apply_apply y.1) },
           { toFun := fun x => ⟨π.symm x.1, fun hm => x.2 ((hiff x.1).mp hm)⟩
             invFun := fun y => ⟨π y.1, fun hm => y.2 ((hiff2 y.1).mp hm)⟩
             left_inv := fun x => Subtype.ext (π.apply_symm_apply x.1)
             right_inv := fun y => Subtype.ext (π.symm_apply_apply y.1) })
        invFun := fun ⟨f1, f2⟩ =>
          let π : Equiv.Perm (Fin c) :=
            { toFun := fun j => if hj : j ∈ K0 then (f1.symm ⟨j, hj⟩).1 else (f2.symm ⟨j, hj⟩).1
              invFun := fun i => if hi : i ∈ X then (f1 ⟨i, hi⟩).1 else (f2 ⟨i, hi⟩).1
              left_inv := fun j => by
                by_cases hj : j ∈ K0
                · simp only [dif_pos hj, dif_pos (f1.symm ⟨j, hj⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
                · simp only [dif_neg hj, dif_neg (f2.symm ⟨j, hj⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
              right_inv := fun i => by
                by_cases hi : i ∈ X
                · simp only [dif_pos hi, dif_pos (f1 ⟨i, hi⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
                · simp only [dif_neg hi, dif_neg (f2 ⟨i, hi⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply] }
          ⟨π, by
            simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and]
            ext i
            simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hi : i ∈ X
            · have hm : π.symm i ∈ K0 := by
                simp only [π, Equiv.symm_mk, Equiv.coe_fn_mk, dif_pos hi]
                exact (f1 ⟨i, hi⟩).2
              have hlt : (π.symm i).val < X.card := by simpa [K0, k] using hm
              exact iff_of_true hlt hi
            · have hm : π.symm i ∉ K0 := by
                simp only [π, Equiv.symm_mk, Equiv.coe_fn_mk, dif_neg hi]
                exact (f2 ⟨i, hi⟩).2
              have hge : ¬ (π.symm i).val < X.card := by simpa [K0, k] using hm
              exact iff_of_false hge hi⟩
        left_inv := fun ⟨π, _⟩ => by
          apply Subtype.ext
          apply Equiv.ext
          intro j
          by_cases hj : j ∈ K0 <;> simp [hj]
        right_inv := fun ⟨f1, f2⟩ => by
          apply Prod.ext
          · ext x; simp [x.2]
          · ext x; simp [x.2] }
    have hcard_eqv : ∀ {β1 β2 : Type} [Fintype β1] [Fintype β2] [DecidableEq β1] [DecidableEq β2],
        Fintype.card β1 = Fintype.card β2 → Fintype.card (β1 ≃ β2) = (Fintype.card β1).factorial := by
      intro β1 β2 _ _ _ _ h
      let eqv := Fintype.equivOfCardEq h
      have hc : (β1 ≃ β2) ≃ Equiv.Perm β1 :=
        { toFun := fun f => f.trans eqv.symm
          invFun := fun g => g.trans eqv
          left_inv := fun f => by ext x; simp
          right_inv := fun g => by ext x; simp }
      rw [Fintype.card_congr hc, Fintype.card_perm]
    have h1 : (hit X).card = Fintype.card {π : Equiv.Perm (Fin c) // π ∈ hit X} :=
      (Fintype.card_coe (hit X)).symm
    rw [h1, Fintype.card_congr eH, Fintype.card_prod]
    have hc1 : Fintype.card {i : Fin c // i ∈ X} = Fintype.card {j : Fin c // j ∈ K0} := by
      rw [Fintype.card_coe, Fintype.card_coe, hK0_card]
    have hc2 : Fintype.card {i : Fin c // i ∉ X} = Fintype.card {j : Fin c // j ∉ K0} := by
      rw [Fintype.card_subtype, Fintype.card_subtype, hXcomp, hK0comp]
    rw [hcard_eqv hc1, hcard_eqv hc2, Fintype.card_coe, Fintype.card_subtype, hXcomp]
  have hlym : img.sum (fun X => X.card.factorial * (c - X.card).factorial) ≤ c.factorial := by
    have h1 : (img.biUnion hit).card = img.sum (fun X => (hit X).card) :=
      Finset.card_biUnion hdisj
    have h2 : (img.biUnion hit).card ≤ c.factorial := by
      have hle := Finset.card_le_univ (img.biUnion hit)
      simpa [Fintype.card_perm, Fintype.card_fin] using hle
    rw [← Finset.sum_congr rfl (fun X _ => hhit_card X), ← h1]
    exact h2
  have hmid_pos : 0 < c.choose (c / 2) := Nat.choose_pos (Nat.div_le_self c 2)
  have hmul_le : img.card * c.factorial ≤ c.choose (c / 2) * c.factorial := by
    have hterm : ∀ X ∈ img,
        c.factorial ≤ c.choose (c / 2) * (X.card.factorial * (c - X.card).factorial) := by
      intro X _
      have hXc : X.card ≤ c := by
        have := Finset.card_le_univ X
        simpa using this
      have hch := Nat.choose_mul_factorial_mul_factorial hXc
      calc
        c.factorial = c.choose X.card * (X.card.factorial * (c - X.card).factorial) := by
          rw [← Nat.mul_assoc, hch]
        _ ≤ c.choose (c / 2) * (X.card.factorial * (c - X.card).factorial) :=
          Nat.mul_le_mul_right _ (choose_le_central c X.card)
    calc
      img.card * c.factorial = img.sum (fun _ => c.factorial) := by
        rw [Finset.sum_const, smul_eq_mul]
      _ ≤ img.sum (fun X => c.choose (c / 2) * (X.card.factorial * (c - X.card).factorial)) :=
        Finset.sum_le_sum hterm
      _ = c.choose (c / 2) * img.sum (fun X => X.card.factorial * (c - X.card).factorial) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ c.choose (c / 2) * c.factorial := Nat.mul_le_mul_left _ hlym
  exact Nat.le_of_mul_le_mul_right hmul_le (Nat.factorial_pos c)

lemma card_perm_eval_eq {n : Nat} (i a : Fin n) :
    n * ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => σ i = a)).card =
      n.factorial := by
  have heq : ∀ a' : Fin n,
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => σ i = a')).card =
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => σ i = a)).card := by
    intro a'
    apply Finset.card_bij (fun σ _ => Equiv.swap a' a * σ)
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simp [Equiv.Perm.mul_apply, hσ]
    · intro σ1 _ σ2 _ h
      exact mul_left_cancel h
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨Equiv.swap a' a * σ, ?_, by simp [← mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp [Equiv.Perm.mul_apply, hσ]
  have hsum : (Finset.univ : Finset (Fin n)).sum
        (fun a' => ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => σ i = a')).card) =
      n.factorial := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) => σ i)
      (fun _ _ => Finset.mem_univ _), Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [Finset.sum_congr rfl (fun a' _ => heq a'), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum
  exact hsum

lemma card_perm_eval_two {n : Nat} {i j a b : Fin n} (hij : i ≠ j) (hab : a ≠ b) :
    n * (n - 1) * ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun σ => σ i = a ∧ σ j = b)).card = n.factorial := by
  set Ta := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => σ i = a)
  set E := (Finset.univ : Finset (Fin n)).erase a
  have hmaps : ∀ σ ∈ Ta, σ j ∈ E := by
    intro σ hσ
    simp only [Ta, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    simp only [E, Finset.mem_erase, Finset.mem_univ, and_true]
    intro heq
    exact hij (σ.injective (hσ.trans heq.symm))
  have hconst : ∀ b' ∈ E,
      (Ta.filter (fun σ => σ j = b')).card = (Ta.filter (fun σ => σ j = b)).card := by
    intro b' hb'
    have h1 : a ≠ b' := (Finset.mem_erase.mp hb').1.symm
    have h2 : a ≠ b := hab
    apply Finset.card_bij (fun σ _ => Equiv.swap b' b * σ)
    · intro σ hσ
      simp only [Ta, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      constructor
      · simp only [Equiv.Perm.mul_apply, hσ.1]
        exact Equiv.swap_apply_of_ne_of_ne h1 h2
      · simp [Equiv.Perm.mul_apply, hσ.2]
    · intro σ1 _ σ2 _ h
      exact mul_left_cancel h
    · intro σ hσ
      simp only [Ta, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨Equiv.swap b' b * σ, ?_, by simp [← mul_assoc]⟩
      simp only [Ta, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · simp only [Equiv.Perm.mul_apply, hσ.1]
        exact Equiv.swap_apply_of_ne_of_ne h1 h2
      · simp [Equiv.Perm.mul_apply, hσ.2]
  have hEcard : E.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  have hTa_eq : Ta.card = (n - 1) * (Ta.filter (fun σ => σ j = b)).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hconst,
      Finset.sum_const, smul_eq_mul, hEcard]
  have hfeq : Ta.filter (fun σ => σ j = b) =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => σ i = a ∧ σ j = b) := by
    ext σ; simp [Ta, and_assoc]
  rw [← hfeq, Nat.mul_assoc, ← hTa_eq]
  exact card_perm_eval_eq i a

lemma card_perm_eval_four {n : Nat} {i1 i2 i3 i4 a1 a2 a3 a4 : Fin n}
    (hi : [i1, i2, i3, i4].Nodup) (ha : [a1, a2, a3, a4].Nodup) :
    n * (n - 1) * (n - 2) * (n - 3) *
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ => σ i1 = a1 ∧ σ i2 = a2 ∧ σ i3 = a3 ∧ σ i4 = a4)).card = n.factorial := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true, ← ne_eq] at hi ha
  rcases hi with ⟨⟨hi12, hi13, hi14⟩, ⟨hi23, hi24⟩, hi34⟩
  rcases ha with ⟨⟨ha12, ha13, ha14⟩, ⟨ha23, ha24⟩, ha34⟩
  set T2 := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => σ i1 = a1 ∧ σ i2 = a2)
  set E2 := ((Finset.univ : Finset (Fin n)).erase a1).erase a2
  have hmaps3 : ∀ σ ∈ T2, σ i3 ∈ E2 := by
    intro σ hσ
    simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    simp only [E2, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => hi23 (σ.injective (hσ.2.trans h.symm)),
      fun h => hi13 (σ.injective (hσ.1.trans h.symm))⟩
  have hconst3 : ∀ b ∈ E2,
      (T2.filter (fun σ => σ i3 = b)).card = (T2.filter (fun σ => σ i3 = a3)).card := by
    intro b hb
    simp only [E2, Finset.mem_erase, Finset.mem_univ, and_true] at hb
    apply Finset.card_bij (fun σ _ => Equiv.swap b a3 * σ)
    · intro σ hσ
      simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [Equiv.Perm.mul_apply, hσ.1.1]
        exact Equiv.swap_apply_of_ne_of_ne hb.2.symm ha13
      · simp only [Equiv.Perm.mul_apply, hσ.1.2]
        exact Equiv.swap_apply_of_ne_of_ne hb.1.symm ha23
      · simp [Equiv.Perm.mul_apply, hσ.2]
    · intro σ1 _ σ2 _ h; exact mul_left_cancel h
    · intro σ hσ
      simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨Equiv.swap b a3 * σ, ?_, by simp [← mul_assoc]⟩
      simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [Equiv.Perm.mul_apply, hσ.1.1]
        exact Equiv.swap_apply_of_ne_of_ne hb.2.symm ha13
      · simp only [Equiv.Perm.mul_apply, hσ.1.2]
        exact Equiv.swap_apply_of_ne_of_ne hb.1.symm ha23
      · simp [Equiv.Perm.mul_apply, hσ.2]
  have hE2card : E2.card = n - 2 := by
    have hmem2 : a2 ∈ (Finset.univ : Finset (Fin n)).erase a1 :=
      Finset.mem_erase.mpr ⟨ha12.symm, Finset.mem_univ a2⟩
    rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem (Finset.mem_univ a1),
      Finset.card_univ, Fintype.card_fin]
    omega
  set T3 := T2.filter (fun σ => σ i3 = a3)
  have hT2_eq : T2.card = (n - 2) * T3.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps3, Finset.sum_congr rfl hconst3,
      Finset.sum_const, smul_eq_mul, hE2card]
  set E3 := E2.erase a3
  have hmaps4 : ∀ σ ∈ T3, σ i4 ∈ E3 := by
    intro σ hσ
    simp only [T3, T2, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    simp only [E3, E2, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => hi34 (σ.injective (hσ.2.trans h.symm)),
      fun h => hi24 (σ.injective (hσ.1.2.trans h.symm)),
      fun h => hi14 (σ.injective (hσ.1.1.trans h.symm))⟩
  have hconst4 : ∀ b ∈ E3,
      (T3.filter (fun σ => σ i4 = b)).card = (T3.filter (fun σ => σ i4 = a4)).card := by
    intro b hb
    simp only [E3, E2, Finset.mem_erase, Finset.mem_univ, and_true] at hb
    apply Finset.card_bij (fun σ _ => Equiv.swap b a4 * σ)
    · intro σ hσ
      simp only [T3, T2, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simp only [Equiv.Perm.mul_apply, hσ.1.1.1]
        exact Equiv.swap_apply_of_ne_of_ne hb.2.2.symm ha14
      · simp only [Equiv.Perm.mul_apply, hσ.1.1.2]
        exact Equiv.swap_apply_of_ne_of_ne hb.2.1.symm ha24
      · simp only [Equiv.Perm.mul_apply, hσ.1.2]
        exact Equiv.swap_apply_of_ne_of_ne hb.1.symm ha34
      · simp [Equiv.Perm.mul_apply, hσ.2]
    · intro σ1 _ σ2 _ h; exact mul_left_cancel h
    · intro σ hσ
      simp only [T3, T2, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨Equiv.swap b a4 * σ, ?_, by simp [← mul_assoc]⟩
      simp only [T3, T2, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simp only [Equiv.Perm.mul_apply, hσ.1.1.1]
        exact Equiv.swap_apply_of_ne_of_ne hb.2.2.symm ha14
      · simp only [Equiv.Perm.mul_apply, hσ.1.1.2]
        exact Equiv.swap_apply_of_ne_of_ne hb.2.1.symm ha24
      · simp only [Equiv.Perm.mul_apply, hσ.1.2]
        exact Equiv.swap_apply_of_ne_of_ne hb.1.symm ha34
      · simp [Equiv.Perm.mul_apply, hσ.2]
  have hE3card : E3.card = n - 3 := by
    have hmem3 : a3 ∈ E2 :=
      Finset.mem_erase.mpr ⟨ha23.symm, Finset.mem_erase.mpr ⟨ha13.symm, Finset.mem_univ a3⟩⟩
    rw [Finset.card_erase_of_mem hmem3, hE2card]
    omega
  have hT3_eq : T3.card = (n - 3) * (T3.filter (fun σ => σ i4 = a4)).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps4, Finset.sum_congr rfl hconst4,
      Finset.sum_const, smul_eq_mul, hE3card]
  have hfeq : T3.filter (fun σ => σ i4 = a4) =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ => σ i1 = a1 ∧ σ i2 = a2 ∧ σ i3 = a3 ∧ σ i4 = a4) := by
    ext σ; simp [T3, T2, and_assoc]
  rw [← hfeq]
  calc
    n * (n - 1) * (n - 2) * (n - 3) * (T3.filter (fun σ => σ i4 = a4)).card
      = n * (n - 1) * ((n - 2) * ((n - 3) * (T3.filter (fun σ => σ i4 = a4)).card)) := by ring
    _ = n * (n - 1) * T2.card := by rw [← hT3_eq, ← hT2_eq]
    _ = n.factorial := card_perm_eval_two hi12 ha12

lemma hoeffding_var {n : Nat} (hn : 2 ≤ n) (F : Fin n → Fin n → ℝ) :
    let X : Equiv.Perm (Fin n) → ℝ := fun σ => ∑ i : Fin n, F i (σ i)
    let μ : ℝ := (∑ i : Fin n, ∑ j : Fin n, F i j) / (n : ℝ)
    let r : Fin n → ℝ := fun i => (∑ j : Fin n, F i j) / (n : ℝ)
    let c : Fin n → ℝ := fun j => (∑ i : Fin n, F i j) / (n : ℝ)
    let g : ℝ := μ / (n : ℝ)
    let B : Fin n → Fin n → ℝ := fun i j => F i j - r i - c j + g
    (∑ σ : Equiv.Perm (Fin n), (X σ - μ) ^ 2) / (n.factorial : ℝ) =
      (∑ i : Fin n, ∑ j : Fin n, B i j ^ 2) / ((n - 1 : Nat) : ℝ) ∧
    (∑ i : Fin n, ∑ j : Fin n, B i j ^ 2) ≤ ∑ i : Fin n, ∑ j : Fin n, (F i j - g) ^ 2 := by
  intro X μ r c g B
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < ((n - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hBrow : ∀ i : Fin n, ∑ j : Fin n, B i j = 0 := by
    intro i
    simp only [B, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsumc : ∑ j : Fin n, c j = μ := by
      simp only [c, μ, ← sum_div_eq]
      rw [Finset.sum_comm]
    have hr : (n : ℝ) * r i = ∑ j : Fin n, F i j := by
      simp only [r]; field_simp [ne_of_gt hn_pos]
    have hg : (n : ℝ) * g = μ := by
      simp only [g]; field_simp [ne_of_gt hn_pos]
    rw [hsumc, hr, hg]
    ring
  have hBcol : ∀ j : Fin n, ∑ i : Fin n, B i j = 0 := by
    intro j
    simp only [B, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsumr : ∑ i : Fin n, r i = μ := by
      simp only [r, μ, ← sum_div_eq]
    have hc : (n : ℝ) * c j = ∑ i : Fin n, F i j := by
      simp only [c]; field_simp [ne_of_gt hn_pos]
    have hg : (n : ℝ) * g = μ := by
      simp only [g]; field_simp [ne_of_gt hn_pos]
    rw [hsumr, hc, hg]
    ring
  have hshift : ∀ σ : Equiv.Perm (Fin n), X σ - μ = ∑ i : Fin n, B i (σ i) := by
    intro σ
    simp only [B, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsumr : ∑ i : Fin n, r i = μ := by simp only [r, μ, ← sum_div_eq]
    have hsumc : ∑ i : Fin n, c (σ i) = μ := by
      rw [Fintype.sum_equiv σ (fun i => c (σ i)) c (fun _ => rfl)]
      simp only [c, μ, ← sum_div_eq]
      rw [Finset.sum_comm]
    have hg : (n : ℝ) * g = μ := by simp only [g]; field_simp [ne_of_gt hn_pos]
    rw [hsumr, hsumc, hg]
    simp only [X]
    ring
  have hexp1 : ∀ (i : Fin n) (h : Fin n → ℝ),
      (∑ σ : Equiv.Perm (Fin n), h (σ i)) / (n.factorial : ℝ) =
        (∑ a : Fin n, h a) / (n : ℝ) := by
    intro i h
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin n) => σ i)
      (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ a : Fin n,
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => σ i = a)).sum
          (fun σ => h (σ i)) = ((n.factorial : ℝ) / (n : ℝ)) * h a := by
      intro a
      have h1 : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => σ i = a),
          h (σ i) = h a := fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hnat : (n : ℝ) * (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun σ => σ i = a)).card : ℝ) = (n.factorial : ℝ) := by
        exact_mod_cast card_perm_eval_eq i a
      exact eq_div_of_mul_eq (ne_of_gt hn_pos) (by linarith)
    rw [Finset.sum_congr rfl (fun a _ => hfib a), ← Finset.mul_sum]
    field_simp [ne_of_gt hfac_pos, ne_of_gt hn_pos]
  have hexp2 : ∀ (i j : Fin n) (hij : i ≠ j) (h : Fin n → Fin n → ℝ),
      (∑ σ : Equiv.Perm (Fin n), h (σ i) (σ j)) / (n.factorial : ℝ) =
        (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, h a b) / ((n : ℝ) * ((n - 1 : Nat) : ℝ)) := by
    intro i j hij h
    let P2 := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)
    have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), (σ i, σ j) ∈ P2 := by
      intro σ _
      simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun heq => hij (σ.injective heq)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ p ∈ P2,
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => (σ i, σ j) = p)).sum
          (fun σ => h (σ i) (σ j)) =
        ((n.factorial : ℝ) / ((n : ℝ) * ((n - 1 : Nat) : ℝ))) * h p.1 p.2 := by
      intro p hp
      have hab : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      have h1 : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => (σ i, σ j) = p),
          h (σ i) (σ j) = h p.1 p.2 := by
        intro σ hσ
        have heq := (Finset.mem_filter.mp hσ).2
        have e1 : σ i = p.1 := congrArg Prod.fst heq
        have e2 : σ j = p.2 := congrArg Prod.snd heq
        rw [e1, e2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hfeq : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => (σ i, σ j) = p) =
          (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => σ i = p.1 ∧ σ j = p.2) := by
        ext σ; simp [Prod.ext_iff]
      rw [hfeq]
      have hnat : ((n : ℝ) * ((n - 1 : Nat) : ℝ)) *
          (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ => σ i = p.1 ∧ σ j = p.2)).card : ℝ) = (n.factorial : ℝ) := by
        exact_mod_cast card_perm_eval_two hij hab
      exact eq_div_of_mul_eq (ne_of_gt (mul_pos hn_pos hn1_pos)) (by linarith)
    rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
    have hP2sum : P2.sum (fun p => h p.1 p.2) =
        ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, h a b := by
      have h1 : P2.sum (fun p => h p.1 p.2) =
          ∑ p : Fin n × Fin n, if p.1 ≠ p.2 then h p.1 p.2 else 0 := Finset.sum_filter _ _
      rw [h1, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_filter]
      congr 1
      ext b
      simp [ne_comm]
    rw [hP2sum]
    field_simp [ne_of_gt hfac_pos, ne_of_gt hn_pos, ne_of_gt hn1_pos]
  constructor
  · have hsq_exp : ∀ σ : Equiv.Perm (Fin n),
        (X σ - μ) ^ 2 = (∑ i : Fin n, B i (σ i) ^ 2) +
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, B i (σ i) * B j (σ j) := by
      intro σ
      rw [hshift σ, sq, Finset.sum_mul]
      have h1 : ∀ i : Fin n, B i (σ i) * ∑ j : Fin n, B j (σ j) =
          B i (σ i) ^ 2 + ∑ j ∈ Finset.univ.erase i, B i (σ i) * B j (σ j) := by
        intro i
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun σ _ => hsq_exp σ), Finset.sum_add_distrib, add_div]
    have hdiag : (∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n, B i (σ i) ^ 2) / (n.factorial : ℝ) =
        (∑ i : Fin n, ∑ j : Fin n, B i j ^ 2) / (n : ℝ) := by
      rw [Finset.sum_comm, sum_div_eq, sum_div_eq]
      exact Finset.sum_congr rfl (fun i _ => hexp1 i (fun a => B i a ^ 2))
    have hoff : (∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          B i (σ i) * B j (σ j)) / (n.factorial : ℝ) =
        (∑ i : Fin n, ∑ j : Fin n, B i j ^ 2) / ((n : ℝ) * ((n - 1 : Nat) : ℝ)) := by
      rw [Finset.sum_comm, sum_div_eq]
      have hinner : ∀ i : Fin n,
          (∑ σ : Equiv.Perm (Fin n), ∑ j ∈ Finset.univ.erase i, B i (σ i) * B j (σ j)) /
            (n.factorial : ℝ) =
          (∑ a : Fin n, B i a ^ 2) / ((n : ℝ) * ((n - 1 : Nat) : ℝ)) := by
        intro i
        rw [Finset.sum_comm, sum_div_eq]
        have heach : ∀ j ∈ (Finset.univ : Finset (Fin n)).erase i,
            (∑ σ : Equiv.Perm (Fin n), B i (σ i) * B j (σ j)) / (n.factorial : ℝ) =
            (- ∑ a : Fin n, B i a * B j a) / ((n : ℝ) * ((n - 1 : Nat) : ℝ)) := by
          intro j hj
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          rw [hexp2 i j hij (fun a b => B i a * B j b)]
          congr 1
          have hsub : ∀ a : Fin n,
              ∑ b ∈ (Finset.univ : Finset (Fin n)).erase a, B i a * B j b = - (B i a * B j a) := by
            intro a
            have h0 : B i a * B j a + ∑ b ∈ (Finset.univ : Finset (Fin n)).erase a, B i a * B j b = 0 := by
              rw [Finset.add_sum_erase Finset.univ (fun b => B i a * B j b) (Finset.mem_univ a),
                ← Finset.mul_sum, hBrow j, mul_zero]
            linarith
          rw [Finset.sum_congr rfl (fun a _ => hsub a), Finset.sum_neg_distrib]
        rw [Finset.sum_congr rfl heach, ← sum_div_eq]
        congr 1
        rw [Finset.sum_neg_distrib, Finset.sum_comm]
        have hcol : ∀ a : Fin n,
            ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, B i a * B j a = - B i a ^ 2 := by
          intro a
          have h0 : B i a * B i a + ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, B i a * B j a = 0 := by
            rw [Finset.add_sum_erase Finset.univ (fun j => B i a * B j a) (Finset.mem_univ i),
              ← Finset.mul_sum, hBcol a, mul_zero]
          linarith [sq (B i a)]
        rw [Finset.sum_congr rfl (fun a _ => hcol a), Finset.sum_neg_distrib, neg_neg]
      rw [Finset.sum_congr rfl (fun i _ => hinner i), ← sum_div_eq]
    rw [hdiag, hoff]
    have hcast : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]
    rw [hcast]
    ring
  · have horth : (∑ i : Fin n, ∑ j : Fin n, (F i j - g) ^ 2) -
        (∑ i : Fin n, ∑ j : Fin n, B i j ^ 2) =
        (n : ℝ) * (∑ i : Fin n, (r i - g) ^ 2) + (n : ℝ) * (∑ j : Fin n, (c j - g) ^ 2) := by
      have hdecomp : ∀ i j : Fin n,
          (F i j - g) ^ 2 - B i j ^ 2 =
            ((r i - g) ^ 2 + (c j - g) ^ 2) +
            2 * B i j * (r i - g) + 2 * B i j * (c j - g) + 2 * (r i - g) * (c j - g) := by
        intro i j
        simp only [B]
        ring
      have h1 : (∑ i : Fin n, ∑ j : Fin n, (F i j - g) ^ 2) -
          (∑ i : Fin n, ∑ j : Fin n, B i j ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n, ((F i j - g) ^ 2 - B i j ^ 2) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ => (Finset.sum_sub_distrib _ _).symm)
      rw [h1, Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hdecomp i j))]
      have hcross1 : ∑ i : Fin n, ∑ j : Fin n, 2 * B i j * (r i - g) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have h : ∑ j : Fin n, 2 * B i j * (r i - g) = (2 * (r i - g)) * ∑ j : Fin n, B i j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
        rw [h, hBrow i, mul_zero]
      have hcross2 : ∑ i : Fin n, ∑ j : Fin n, 2 * B i j * (c j - g) = 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro j _
        have h : ∑ i : Fin n, 2 * B i j * (c j - g) = (2 * (c j - g)) * ∑ i : Fin n, B i j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
        rw [h, hBcol j, mul_zero]
      have hcross3 : ∑ i : Fin n, ∑ j : Fin n, 2 * (r i - g) * (c j - g) = 0 := by
        have hsumc0 : ∑ j : Fin n, (c j - g) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hsc : ∑ j : Fin n, c j = μ := by simp only [c, μ, ← sum_div_eq]; rw [Finset.sum_comm]
          have hg : (n : ℝ) * g = μ := by simp only [g]; field_simp [ne_of_gt hn_pos]
          linarith
        apply Finset.sum_eq_zero
        intro i _
        have h : ∑ j : Fin n, 2 * (r i - g) * (c j - g) = (2 * (r i - g)) * ∑ j : Fin n, (c j - g) := by
          rw [Finset.mul_sum]
        rw [h, hsumc0, mul_zero]
      have hmain : ∑ i : Fin n, ∑ j : Fin n, ((r i - g) ^ 2 + (c j - g) ^ 2) =
          (n : ℝ) * (∑ i : Fin n, (r i - g) ^ 2) + (n : ℝ) * (∑ j : Fin n, (c j - g) ^ 2) := by
        have h : ∀ i : Fin n, ∑ j : Fin n, ((r i - g) ^ 2 + (c j - g) ^ 2) =
            (n : ℝ) * (r i - g) ^ 2 + ∑ j : Fin n, (c j - g) ^ 2 := by
          intro i
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsp : ∀ f1 f2 : Fin n → Fin n → ℝ,
          ∑ i : Fin n, ∑ j : Fin n, (f1 i j + f2 i j) =
            (∑ i : Fin n, ∑ j : Fin n, f1 i j) + ∑ i : Fin n, ∑ j : Fin n, f2 i j := by
        intro f1 f2; simp_rw [Finset.sum_add_distrib]
      rw [hsp, hsp, hsp, hmain, hcross1, hcross2, hcross3]
      ring
    have hnn1 : 0 ≤ (n : ℝ) * ∑ i : Fin n, (r i - g) ^ 2 :=
      mul_nonneg (le_of_lt hn_pos) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
    have hnn2 : 0 ≤ (n : ℝ) * ∑ j : Fin n, (c j - g) ^ 2 :=
      mul_nonneg (le_of_lt hn_pos) (Finset.sum_nonneg (fun j _ => sq_nonneg _))
    linarith

lemma sin_taylor_bound (a b u : ℝ) :
    |(Real.sin (u * b) - Real.sin (u * a)) - u * (b - a) * Real.cos (u * a)| ≤
      u ^ 2 * (b - a) ^ 2 := by
  by_cases h0 : u * b = u * a
  · have h1 : u * (b - a) = 0 := by linarith
    rw [h0, sub_self, h1, zero_mul, sub_zero, abs_zero]
    positivity
  · have hcos_lip : ∀ x y : ℝ, |Real.cos y - Real.cos x| ≤ |y - x| := by
      intro x y
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.cos (fun t => -Real.sin t) hlt
          Real.continuous_cos.continuousOn (fun t _ => Real.hasDerivAt_cos t)
        have heq : Real.cos y - Real.cos x = (-Real.sin c) * (y - x) := by
          rw [hc]; field_simp [ne_of_gt (sub_pos.mpr hlt)]
        rw [heq, abs_mul, abs_neg]
        calc
          |Real.sin c| * |y - x| ≤ 1 * |y - x| :=
            mul_le_mul_of_nonneg_right (Real.abs_sin_le_one c) (abs_nonneg _)
          _ = |y - x| := one_mul _
      · simp
      · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.cos (fun t => -Real.sin t) hgt
          Real.continuous_cos.continuousOn (fun t _ => Real.hasDerivAt_cos t)
        have heq : Real.cos x - Real.cos y = (-Real.sin c) * (x - y) := by
          rw [hc]; field_simp [ne_of_gt (sub_pos.mpr hgt)]
        have heq2 : Real.cos y - Real.cos x = Real.sin c * (x - y) := by linarith
        rw [heq2, abs_mul, abs_sub_comm y x]
        calc
          |Real.sin c| * |x - y| ≤ 1 * |x - y| :=
            mul_le_mul_of_nonneg_right (Real.abs_sin_le_one c) (abs_nonneg _)
          _ = |x - y| := one_mul _
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hlt
        Real.continuous_sin.continuousOn (fun t _ => Real.hasDerivAt_sin t)
      have heq : Real.sin (u * b) - Real.sin (u * a) = Real.cos c * (u * b - u * a) := by
        have hne : u * a - u * b ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
        rw [hc, div_mul_eq_mul_div, eq_div_iff hne]
        ring
      have hrew : (Real.sin (u * b) - Real.sin (u * a)) - u * (b - a) * Real.cos (u * a) =
          (Real.cos c - Real.cos (u * a)) * (u * (b - a)) := by rw [heq]; ring
      rw [hrew, abs_mul]
      have hdist : |c - u * a| ≤ |u * (b - a)| := by
        rw [abs_of_neg (by linarith [hc_mem.2]), abs_of_neg (by linarith : u * (b - a) < 0)]
        linarith [hc_mem.1]
      calc
        |Real.cos c - Real.cos (u * a)| * |u * (b - a)|
          ≤ |c - u * a| * |u * (b - a)| :=
            mul_le_mul_of_nonneg_right (hcos_lip (u * a) c) (abs_nonneg _)
        _ ≤ |u * (b - a)| * |u * (b - a)| :=
            mul_le_mul_of_nonneg_right hdist (abs_nonneg _)
        _ = u ^ 2 * (b - a) ^ 2 := by rw [← sq, sq_abs]; ring
    · obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hgt
        Real.continuous_sin.continuousOn (fun t _ => Real.hasDerivAt_sin t)
      have heq : Real.sin (u * b) - Real.sin (u * a) = Real.cos c * (u * b - u * a) := by
        have hne : u * b - u * a ≠ 0 := ne_of_gt (sub_pos.mpr hgt)
        rw [hc, div_mul_eq_mul_div, eq_div_iff hne]
      have hrew : (Real.sin (u * b) - Real.sin (u * a)) - u * (b - a) * Real.cos (u * a) =
          (Real.cos c - Real.cos (u * a)) * (u * (b - a)) := by rw [heq]; ring
      rw [hrew, abs_mul]
      have hdist : |c - u * a| ≤ |u * (b - a)| := by
        rw [abs_of_pos (by linarith [hc_mem.1]), abs_of_pos (by linarith : 0 < u * (b - a))]
        linarith [hc_mem.2]
      calc
        |Real.cos c - Real.cos (u * a)| * |u * (b - a)|
          ≤ |c - u * a| * |u * (b - a)| :=
            mul_le_mul_of_nonneg_right (hcos_lip (u * a) c) (abs_nonneg _)
        _ ≤ |u * (b - a)| * |u * (b - a)| :=
            mul_le_mul_of_nonneg_right hdist (abs_nonneg _)
        _ = u ^ 2 * (b - a) ^ 2 := by rw [← sq, sq_abs]; ring

lemma integral_cos_gaussian (lam : ℝ) (hlam : 0 < lam) (w : ℝ) :
    ∫ (u : ℝ), Real.cos (w * u) * Real.exp (- u ^ 2 / (2 * lam)) =
      Real.sqrt (2 * Real.pi * lam) * Real.exp (- lam * w ^ 2 / 2) := by
  have hb : (0 : ℝ) < ((1 / (2 * lam) : ℝ) : ℂ).re := by
    simp only [Complex.ofReal_re]
    positivity
  have hf := fourierIntegral_gaussian hb (w : ℂ)
  have hint_c : MeasureTheory.Integrable
      (fun x : ℝ => Complex.exp (Complex.I * (w : ℂ) * (x : ℂ)) *
        Complex.exp (-((1 / (2 * lam) : ℝ) : ℂ) * (x : ℂ) ^ 2)) MeasureTheory.volume := by
    have hdom := integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * lam))
    refine hdom.mono' ?_ ?_
    · exact ((Complex.continuous_exp.comp (by fun_prop)).mul
        (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul]
      have h1 : ‖Complex.exp (Complex.I * (w : ℂ) * (x : ℂ))‖ = 1 := by
        have heq : Complex.I * (w : ℂ) * (x : ℂ) = ((w * x : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I]
      have h2 : ‖Complex.exp (-((1 / (2 * lam) : ℝ) : ℂ) * (x : ℂ) ^ 2)‖ =
          Real.exp (-(1 / (2 * lam)) * x ^ 2) := by
        have heq : -((1 / (2 * lam) : ℝ) : ℂ) * (x : ℂ) ^ 2 = ((-(1 / (2 * lam)) * x ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [heq, Complex.norm_exp_ofReal]
      rw [h1, h2, one_mul]
  have hre := congrArg Complex.re hf
  have hcomm : Complex.re (∫ (x : ℝ), Complex.exp (Complex.I * (w : ℂ) * (x : ℂ)) *
      Complex.exp (-((1 / (2 * lam) : ℝ) : ℂ) * (x : ℂ) ^ 2)) =
      ∫ (x : ℝ), Complex.re (Complex.exp (Complex.I * (w : ℂ) * (x : ℂ)) *
        Complex.exp (-((1 / (2 * lam) : ℝ) : ℂ) * (x : ℂ) ^ 2)) :=
    (Complex.reCLM.integral_comp_comm hint_c).symm
  rw [hcomm] at hre
  have hlhs : (fun x : ℝ => Complex.re (Complex.exp (Complex.I * (w : ℂ) * (x : ℂ)) *
      Complex.exp (-((1 / (2 * lam) : ℝ) : ℂ) * (x : ℂ) ^ 2))) =
      (fun u : ℝ => Real.cos (w * u) * Real.exp (- u ^ 2 / (2 * lam))) := by
    funext u
    have e1 : Complex.I * (w : ℂ) * (u : ℂ) = ((w * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have e2 : -((1 / (2 * lam) : ℝ) : ℂ) * (u : ℂ) ^ 2 = ((- u ^ 2 / (2 * lam) : ℝ) : ℂ) := by
      push_cast; ring
    rw [e1, e2, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hrhs : Complex.re (((Real.pi : ℂ) / ((1 / (2 * lam) : ℝ) : ℂ)) ^ ((1 : ℂ) / 2) *
      Complex.exp (-(w : ℂ) ^ 2 / (4 * ((1 / (2 * lam) : ℝ) : ℂ)))) =
      Real.sqrt (2 * Real.pi * lam) * Real.exp (- lam * w ^ 2 / 2) := by
    have h1 : (Real.pi : ℂ) / ((1 / (2 * lam) : ℝ) : ℂ) = ((2 * Real.pi * lam : ℝ) : ℂ) := by
      push_cast; field_simp [ne_of_gt hlam]
    have h2 : -(w : ℂ) ^ 2 / (4 * ((1 / (2 * lam) : ℝ) : ℂ)) = ((- lam * w ^ 2 / 2 : ℝ) : ℂ) := by
      push_cast; field_simp [ne_of_gt hlam]; ring
    have h3 : ((2 * Real.pi * lam : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = ((Real.sqrt (2 * Real.pi * lam) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow]
      have hnn : (0 : ℝ) ≤ 2 * Real.pi * lam := by positivity
      have hcast : ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℂ)) := by norm_num
      rw [hcast, ← Complex.ofReal_cpow hnn]
    rw [h1, h2, h3, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hlhs, hrhs] at hre
  exact hre

lemma integral_finset_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) MeasureTheory.volume) :
    ∫ (u : ℝ), s.sum (fun i => f i u) = s.sum (fun i => ∫ (u : ℝ), f i u) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, MeasureTheory.Integrable (f i) MeasureTheory.volume :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : MeasureTheory.Integrable (fun u => s.sum (fun i => f i u)) MeasureTheory.volume := by
      clear ih hfa hf ha
      induction s using Finset.induction with
      | empty => simpa using MeasureTheory.integrable_zero ℝ ℝ MeasureTheory.volume
      | insert b t hb iht =>
        have h1 : (fun u => (insert b t).sum (fun i => f i u)) =
            (fun u => f b u + t.sum (fun i => f i u)) := by
          funext u; exact Finset.sum_insert hb
        rw [h1]
        exact (hfs b (Finset.mem_insert_self b t)).add
          (iht (fun i hi => hfs i (Finset.mem_insert_of_mem hi)))
    have hfun : (fun u => (insert a s).sum (fun i => f i u)) =
        (fun u => f a u + s.sum (fun i => f i u)) := by
      funext u; exact Finset.sum_insert ha
    rw [hfun, MeasureTheory.integral_add hfa hsum_int, ih hfs, Finset.sum_insert ha]

lemma sum_exp_int_bound (a : ℝ) (ha : 0 < a) (M : Nat) :
    (Finset.range M).sum (fun k => Real.exp (- a * ((k : ℝ) ^ 2))) ≤
      1 + (1 / 2) * Real.sqrt (Real.pi / a) := by
  have hint : MeasureTheory.Integrable (fun x : ℝ => Real.exp (- a * x ^ 2)) MeasureTheory.volume :=
    integrable_exp_neg_mul_sq ha
  have hstep : ∀ k : Nat, Real.exp (- a * (((k + 1 : Nat) : ℝ) ^ 2)) ≤
      ∫ (x : ℝ) in Set.Ioc (k : ℝ) ((k + 1 : Nat) : ℝ), Real.exp (- a * x ^ 2) := by
    intro k
    have hconst : Real.exp (- a * (((k + 1 : Nat) : ℝ) ^ 2)) =
        ∫ (_x : ℝ) in Set.Ioc (k : ℝ) ((k + 1 : Nat) : ℝ), Real.exp (- a * (((k + 1 : Nat) : ℝ) ^ 2)) := by
      rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, Real.volume_Ioc]
      have hsub : ((k + 1 : Nat) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
      rw [hsub, ENNReal.toReal_ofReal (by norm_num), one_smul]
    rw [hconst]
    apply MeasureTheory.setIntegral_mono_on
    · exact MeasureTheory.integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    · exact hint.integrableOn
    · exact measurableSet_Ioc
    · intro x hx
      apply Real.exp_le_exp.mpr
      have hx1 : (0 : ℝ) ≤ x := le_trans (Nat.cast_nonneg k) (le_of_lt hx.1)
      have hx2 : x ^ 2 ≤ ((k + 1 : Nat) : ℝ) ^ 2 := by nlinarith [hx.2]
      nlinarith
  have hsum_int : ∀ m : Nat,
      (Finset.range m).sum (fun k => Real.exp (- a * (((k + 1 : Nat) : ℝ) ^ 2))) ≤
        ∫ (x : ℝ) in Set.Ioc (0 : ℝ) (m : ℝ), Real.exp (- a * x ^ 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hun : Set.Ioc (0 : ℝ) ((m + 1 : Nat) : ℝ) =
          Set.Ioc (0 : ℝ) (m : ℝ) ∪ Set.Ioc (m : ℝ) ((m + 1 : Nat) : ℝ) := by
        ext x
        simp only [Set.mem_Ioc, Set.mem_union]
        have hle : (m : ℝ) ≤ ((m + 1 : Nat) : ℝ) := by push_cast; linarith
        constructor
        · intro ⟨h0, h1⟩
          by_cases hm : x ≤ (m : ℝ)
          · exact Or.inl ⟨h0, hm⟩
          · exact Or.inr ⟨lt_of_not_ge hm, h1⟩
        · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
          · exact ⟨h0, le_trans h1 hle⟩
          · exact ⟨lt_of_le_of_lt (Nat.cast_nonneg m) h0, h1⟩
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) (m : ℝ)) (Set.Ioc (m : ℝ) ((m + 1 : Nat) : ℝ)) := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        linarith [hx1.2, hx2.1]
      rw [hun, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn]
      linarith [hstep m]
  have hhalf_int : ∫ (x : ℝ) in Set.Ioi (0 : ℝ), Real.exp (- a * x ^ 2) =
      (1 / 2) * Real.sqrt (Real.pi / a) := by
    have hfull := integral_gaussian a
    have hsplit : ∫ (x : ℝ), Real.exp (- a * x ^ 2) =
        (∫ (x : ℝ) in Set.Iic (0 : ℝ), Real.exp (- a * x ^ 2)) +
        (∫ (x : ℝ) in Set.Ioi (0 : ℝ), Real.exp (- a * x ^ 2)) := by
      have hun : (Set.Iic (0 : ℝ)) ∪ (Set.Ioi (0 : ℝ)) = Set.univ := Set.Iic_union_Ioi
      have hd : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi (0 : ℝ)) := Set.disjoint_left.mpr (fun x h1 h2 => by linarith [Set.mem_Iic.mp h1, Set.mem_Ioi.mp h2])
      rw [← MeasureTheory.setIntegral_union hd measurableSet_Ioi hint.integrableOn hint.integrableOn,
        hun, MeasureTheory.setIntegral_univ]
    have hsym : ∫ (x : ℝ) in Set.Iic (0 : ℝ), Real.exp (- a * x ^ 2) =
        ∫ (x : ℝ) in Set.Ioi (0 : ℝ), Real.exp (- a * x ^ 2) := by
      have := integral_comp_neg_Ioi (0 : ℝ) (fun x : ℝ => Real.exp (- a * x ^ 2))
      simpa using this.symm
    linarith
  have hle_half : ∀ m : Nat,
      ∫ (x : ℝ) in Set.Ioc (0 : ℝ) (m : ℝ), Real.exp (- a * x ^ 2) ≤
        ∫ (x : ℝ) in Set.Ioi (0 : ℝ), Real.exp (- a * x ^ 2) := by
    intro m
    exact MeasureTheory.setIntegral_mono_set hint.integrableOn
      (Filter.Eventually.of_forall (fun x => le_of_lt (Real.exp_pos _)))
      (Filter.Eventually.of_forall (fun x hx => hx.1))
  cases M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ m =>
    rw [Finset.sum_range_succ']
    have h0 : Real.exp (- a * ((0 : Nat) : ℝ) ^ 2) = 1 := by simp
    rw [h0]
    linarith [hsum_int m, hle_half m, hhalf_int]

noncomputable abbrev permA {n : Nat} (P : Finset (Fin n × Fin n)) (i j : Fin n) : ℝ :=
  if (i, j) ∈ P then 1 else 0

noncomputable abbrev permX {n : Nat} (P : Finset (Fin n × Fin n)) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, permA P i (σ i)

noncomputable abbrev permMu {n : Nat} (P : Finset (Fin n × Fin n)) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, permA P i j) / (n : ℝ)

noncomputable abbrev permVar {n : Nat} (P : Finset (Fin n × Fin n)) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), (permX P σ - permMu P) ^ 2) / (n.factorial : ℝ)

noncomputable abbrev permDelta {n : Nat} (P : Finset (Fin n × Fin n)) (σ : Equiv.Perm (Fin n)) (I J : Fin n) : ℝ :=
  permA P I (σ J) + permA P J (σ I) - permA P I (σ I) - permA P J (σ J)

noncomputable abbrev permS {n : Nat} (P : Finset (Fin n × Fin n)) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ I : Fin n, ∑ J : Fin n, permDelta P σ I J ^ 2

noncomputable abbrev permRA {n : Nat} (P : Finset (Fin n × Fin n)) (i : Fin n) : ℝ :=
  ∑ j : Fin n, permA P i j

noncomputable abbrev permCA {n : Nat} (P : Finset (Fin n × Fin n)) (j : Fin n) : ℝ :=
  ∑ i : Fin n, permA P i j

noncomputable abbrev permLin {n : Nat} (P : Finset (Fin n × Fin n)) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ I : Fin n, (2 * (n : ℝ) - 4 * permRA P I - 4 * permCA P (σ I)) * permA P I (σ I)

noncomputable abbrev permT1 {n : Nat} (P : Finset (Fin n × Fin n)) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ I : Fin n, ∑ J : Fin n, permA P I (σ J) * permA P J (σ I)

lemma perm_hits_var_ub {n : Nat} (hn : 2 ≤ n) (P : Finset (Fin n × Fin n)) :
    permVar P ≤ (n : ℝ) ^ 2 / (4 * ((n - 1 : Nat) : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let A := permA P
  let μ := permMu P
  have hhoeff := hoeffding_var hn A
  have h1 := hhoeff.1
  have h2 := hhoeff.2
  have hsum_le : ∑ i : Fin n, ∑ j : Fin n, (A i j - μ / (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 / 4 := by
    set g : ℝ := μ / (n : ℝ)
    have hA01 : ∀ i j : Fin n, A i j ^ 2 = A i j := by
      intro i j; by_cases h : (i, j) ∈ P <;> simp [A, permA, h]
    have htot : ∑ i : Fin n, ∑ j : Fin n, A i j = (n : ℝ) ^ 2 * g := by
      simp only [g, μ, permMu]; field_simp [ne_of_gt hn_pos]; rfl
    have hexp : ∑ i : Fin n, ∑ j : Fin n, (A i j - g) ^ 2 = (n : ℝ) ^ 2 * g * (1 - g) := by
      have hstep : ∀ i j : Fin n, (A i j - g) ^ 2 = A i j * (1 - 2 * g) + g ^ 2 := by
        intro i j; have := hA01 i j; nlinarith
      simp_rw [hstep, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, htot]
      ring
    rw [hexp]
    nlinarith [sq_nonneg (g - 1 / 2)]
  have hn1_pos : (0 : ℝ) < ((n - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hle : permVar P ≤ ((n : ℝ) ^ 2 / 4) / ((n - 1 : Nat) : ℝ) := by
    change permVar P = _ at h1
    rw [h1]
    exact div_le_div_of_nonneg_right (le_trans h2 hsum_le) (le_of_lt hn1_pos)
  have hr : ((n : ℝ) ^ 2 / 4) / ((n - 1 : Nat) : ℝ) = (n : ℝ) ^ 2 / (4 * ((n - 1 : Nat) : ℝ)) := by ring
  linarith

lemma perm_hits_basic {n : Nat} (hn : 2 ≤ n) (P : Finset (Fin n × Fin n)) :
    (∀ (σ : Equiv.Perm (Fin n)) (I J : Fin n),
      permX P (σ * Equiv.swap I J) - permX P σ = permDelta P σ I J) ∧
    (∀ (σ : Equiv.Perm (Fin n)) (I J : Fin n), |permDelta P σ I J| ≤ 2) ∧
    (∀ σ : Equiv.Perm (Fin n),
      ∑ I : Fin n, ∑ J : Fin n, permDelta P σ I J = - 2 * (n : ℝ) * (permX P σ - permMu P)) ∧
    (∀ (g : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ) (I J : Fin n),
      ∑ σ : Equiv.Perm (Fin n), g σ (σ * Equiv.swap I J) =
        ∑ σ : Equiv.Perm (Fin n), g (σ * Equiv.swap I J) σ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let A := permA P
  let X := permX P
  let μ := permMu P
  let Δ := permDelta P
  have hswap_diff : ∀ (σ : Equiv.Perm (Fin n)) (I J : Fin n),
      X (σ * Equiv.swap I J) - X σ = Δ σ I J := by
    intro σ I J
    by_cases hIJ : I = J
    · subst hIJ
      have h1 : σ * Equiv.swap I I = σ := by apply Equiv.ext; intro x; simp
      rw [h1, sub_self]
      simp [Δ, permDelta]
    · have h1 : X (σ * Equiv.swap I J) - X σ =
          ∑ t : Fin n, (A t (σ (Equiv.swap I J t)) - A t (σ t)) := by
        simp only [X, permX, Equiv.Perm.mul_apply, Finset.sum_sub_distrib]; rfl
      rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ I)]
      have hJmem : J ∈ (Finset.univ : Finset (Fin n)).erase I :=
        Finset.mem_erase.mpr ⟨Ne.symm hIJ, Finset.mem_univ J⟩
      rw [← Finset.add_sum_erase _ _ hJmem]
      have hrest : (((Finset.univ : Finset (Fin n)).erase I).erase J).sum
          (fun t => A t (σ (Equiv.swap I J t)) - A t (σ t)) = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        simp only [Finset.mem_erase] at ht
        rw [Equiv.swap_apply_of_ne_of_ne ht.2.1 ht.1, sub_self]
      rw [hrest, add_zero, Equiv.swap_apply_left, Equiv.swap_apply_right]
      simp only [Δ, permDelta, permDelta]
      ring
  have hΔ_abs : ∀ (σ : Equiv.Perm (Fin n)) (I J : Fin n), |Δ σ I J| ≤ 2 := by
    intro σ I J
    have h01 : ∀ i j : Fin n, 0 ≤ A i j ∧ A i j ≤ 1 := by
      intro i j; by_cases h : (i, j) ∈ P <;> simp [A, permA, h]
    rcases h01 I (σ J) with ⟨_, _⟩
    rcases h01 J (σ I) with ⟨_, _⟩
    rcases h01 I (σ I) with ⟨_, _⟩
    rcases h01 J (σ J) with ⟨_, _⟩
    simp only [Δ, permDelta, permDelta]
    rw [abs_le]
    constructor <;> linarith
  have hlin : ∀ σ : Equiv.Perm (Fin n),
      ∑ I : Fin n, ∑ J : Fin n, Δ σ I J = - 2 * (n : ℝ) * (X σ - μ) := by
    intro σ
    have h1 : ∑ I : Fin n, ∑ J : Fin n, Δ σ I J =
        (∑ I : Fin n, ∑ J : Fin n, A I (σ J)) + (∑ I : Fin n, ∑ J : Fin n, A J (σ I)) -
        (∑ I : Fin n, ∑ J : Fin n, A I (σ I)) - (∑ I : Fin n, ∑ J : Fin n, A J (σ J)) := by
      simp only [Δ, permDelta, Finset.sum_sub_distrib, Finset.sum_add_distrib]; rfl
    have ha : ∑ I : Fin n, ∑ J : Fin n, A I (σ J) = (n : ℝ) * μ := by
      have : ∀ I : Fin n, ∑ J : Fin n, A I (σ J) = ∑ j : Fin n, A I j :=
        fun I => Fintype.sum_equiv σ (fun J => A I (σ J)) (fun j => A I j) (fun _ => rfl)
      rw [Finset.sum_congr rfl (fun I _ => this I)]
      simp only [μ, permMu]; field_simp [ne_of_gt hn_pos]; rfl
    have hb : ∑ I : Fin n, ∑ J : Fin n, A J (σ I) = (n : ℝ) * μ := by
      rw [Finset.sum_comm]; exact ha
    have hc : ∑ I : Fin n, ∑ J : Fin n, A I (σ I) = (n : ℝ) * X σ := by
      have : ∀ I : Fin n, ∑ _J : Fin n, A I (σ I) = (n : ℝ) * A I (σ I) := by
        intro I; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_congr rfl (fun I _ => this I), ← Finset.mul_sum]
    have hd : ∑ I : Fin n, ∑ J : Fin n, A J (σ J) = (n : ℝ) * X σ := by
      rw [Finset.sum_comm]; exact hc
    rw [h1, ha, hb, hc, hd]
    ring
  have hexch : ∀ (g : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ) (I J : Fin n),
      ∑ σ : Equiv.Perm (Fin n), g σ (σ * Equiv.swap I J) =
        ∑ σ : Equiv.Perm (Fin n), g (σ * Equiv.swap I J) σ := by
    intro g I J
    exact Fintype.sum_equiv (Equiv.mulRight (Equiv.swap I J))
      (fun σ => g σ (σ * Equiv.swap I J))
      (fun σ => g (σ * Equiv.swap I J) σ)
      (fun σ => by change g σ (σ * Equiv.swap I J) = g ((σ * Equiv.swap I J) * Equiv.swap I J) (σ * Equiv.swap I J); simp [mul_assoc])
  exact ⟨hswap_diff, hΔ_abs, hlin, hexch⟩

lemma perm_hits_EX4_ES {n : Nat} (hn100 : 100 ≤ n) (P : Finset (Fin n × Fin n)) :
    (∑ σ : Equiv.Perm (Fin n), (permX P σ - permMu P) ^ 4) / (n.factorial : ℝ) ≤ 3 * (n : ℝ) ^ 2 ∧
    (∑ σ : Equiv.Perm (Fin n), permS P σ) / (n.factorial : ℝ) = 4 * (n : ℝ) * permVar P := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  let X := permX P
  let μ := permMu P
  let vX := permVar P
  let Δ := permDelta P
  let S := permS P
  have hvX_ub : vX ≤ (n : ℝ) ^ 2 / (4 * ((n - 1 : Nat) : ℝ)) := perm_hits_var_ub (by omega) P
  obtain ⟨hswap_diff0, hΔ_abs, hlin0, hexch⟩ := perm_hits_basic (by omega) P
  have hswap_diff : ∀ (σ : Equiv.Perm (Fin n)) (I J : Fin n), X (σ * Equiv.swap I J) - X σ = Δ σ I J := hswap_diff0
  have hlin : ∀ σ : Equiv.Perm (Fin n), ∑ I : Fin n, ∑ J : Fin n, Δ σ I J = - 2 * (n : ℝ) * (X σ - μ) := hlin0
  constructor
  ·
      have h1 : ∑ σ : Equiv.Perm (Fin n), (X σ - μ) ^ 4 =
          (1 / (4 * (n : ℝ))) * ∑ I : Fin n, ∑ J : Fin n, ∑ σ : Equiv.Perm (Fin n),
            (X (σ * Equiv.swap I J) - X σ) * ((X (σ * Equiv.swap I J) - μ) ^ 3 - (X σ - μ) ^ 3) := by
        have hlhs : (- 2 * (n : ℝ)) * ∑ σ : Equiv.Perm (Fin n), (X σ - μ) ^ 4 =
            ∑ I : Fin n, ∑ J : Fin n, ∑ σ : Equiv.Perm (Fin n),
              (X (σ * Equiv.swap I J) - X σ) * (X σ - μ) ^ 3 := by
          rw [Finset.mul_sum]
          have hstep : ∀ σ : Equiv.Perm (Fin n),
              (- 2 * (n : ℝ)) * (X σ - μ) ^ 4 =
                (∑ I : Fin n, ∑ J : Fin n, (X (σ * Equiv.swap I J) - X σ)) * (X σ - μ) ^ 3 := by
            intro σ
            simp_rw [hswap_diff σ]
            rw [hlin σ]
            ring
          rw [Finset.sum_congr rfl (fun σ _ => hstep σ)]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro I _
          rw [Finset.sum_comm]
        have hsym : ∀ I J : Fin n,
            ∑ σ : Equiv.Perm (Fin n), (X (σ * Equiv.swap I J) - X σ) * (X σ - μ) ^ 3 =
              - ∑ σ : Equiv.Perm (Fin n),
                (X (σ * Equiv.swap I J) - X σ) * (X (σ * Equiv.swap I J) - μ) ^ 3 := by
          intro I J
          rw [hexch (fun σ1 σ2 => (X σ2 - X σ1) * (X σ1 - μ) ^ 3) I J, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun σ _ => by ring)
        have hcomb : (4 * (n : ℝ)) * ∑ σ : Equiv.Perm (Fin n), (X σ - μ) ^ 4 =
            ∑ I : Fin n, ∑ J : Fin n, ∑ σ : Equiv.Perm (Fin n),
              (X (σ * Equiv.swap I J) - X σ) * ((X (σ * Equiv.swap I J) - μ) ^ 3 - (X σ - μ) ^ 3) := by
          have h2 : ∑ I : Fin n, ∑ J : Fin n, ∑ σ : Equiv.Perm (Fin n),
              (X (σ * Equiv.swap I J) - X σ) * ((X (σ * Equiv.swap I J) - μ) ^ 3 - (X σ - μ) ^ 3) =
              - 2 * ∑ I : Fin n, ∑ J : Fin n, ∑ σ : Equiv.Perm (Fin n),
                (X (σ * Equiv.swap I J) - X σ) * (X σ - μ) ^ 3 := by
            have hin : ∀ I J : Fin n,
                ∑ σ : Equiv.Perm (Fin n), (X (σ * Equiv.swap I J) - X σ) *
                  ((X (σ * Equiv.swap I J) - μ) ^ 3 - (X σ - μ) ^ 3) =
                - 2 * ∑ σ : Equiv.Perm (Fin n),
                  (X (σ * Equiv.swap I J) - X σ) * (X σ - μ) ^ 3 := by
              intro I J
              have hs : ∀ σ : Equiv.Perm (Fin n),
                  (X (σ * Equiv.swap I J) - X σ) * ((X (σ * Equiv.swap I J) - μ) ^ 3 - (X σ - μ) ^ 3) =
                  (X (σ * Equiv.swap I J) - X σ) * (X (σ * Equiv.swap I J) - μ) ^ 3 -
                  (X (σ * Equiv.swap I J) - X σ) * (X σ - μ) ^ 3 := fun σ => by ring
              rw [Finset.sum_congr rfl (fun σ _ => hs σ), Finset.sum_sub_distrib]
              linarith [hsym I J]
            rw [Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun J _ => hin I J))]
            simp_rw [← Finset.mul_sum]
          rw [h2, ← hlhs]
          ring
        field_simp [ne_of_gt hn_pos]
        linarith
      have hterm_le : ∀ (σ : Equiv.Perm (Fin n)) (I J : Fin n),
          (X (σ * Equiv.swap I J) - X σ) * ((X (σ * Equiv.swap I J) - μ) ^ 3 - (X σ - μ) ^ 3) ≤
            6 * ((X (σ * Equiv.swap I J) - μ) ^ 2 + (X σ - μ) ^ 2) := by
        intro σ I J
        set a := X σ - μ
        set b := X (σ * Equiv.swap I J) - μ
        have hab_sq : (b - a) ^ 2 ≤ 4 := by
          have heq : b - a = Δ σ I J := by
            simp only [a, b]; linarith [hswap_diff σ I J]
          rw [heq, ← sq_abs]
          have := hΔ_abs σ I J
          nlinarith [abs_nonneg (Δ σ I J)]
        have hfac : (X (σ * Equiv.swap I J) - X σ) * (b ^ 3 - a ^ 3) =
            (b - a) ^ 2 * (a ^ 2 + a * b + b ^ 2) := by
          have : X (σ * Equiv.swap I J) - X σ = b - a := by simp only [a, b]; ring
          rw [this]; ring
        have hmid : a ^ 2 + a * b + b ^ 2 ≤ (3 / 2 : ℝ) * (a ^ 2 + b ^ 2) := by
          nlinarith [sq_nonneg (a - b)]
        have hnn : 0 ≤ a ^ 2 + a * b + b ^ 2 := by
          nlinarith [sq_nonneg (a + b / 2), sq_nonneg b]
        rw [hfac]
        nlinarith [sq_nonneg (b - a)]
      have hsum_le : ∑ σ : Equiv.Perm (Fin n), (X σ - μ) ^ 4 ≤
          3 * (n : ℝ) * ∑ σ : Equiv.Perm (Fin n), (X σ - μ) ^ 2 := by
        rw [h1]
        have hbd : ∑ I : Fin n, ∑ J : Fin n, ∑ σ : Equiv.Perm (Fin n),
              (X (σ * Equiv.swap I J) - X σ) * ((X (σ * Equiv.swap I J) - μ) ^ 3 - (X σ - μ) ^ 3) ≤
            ∑ I : Fin n, ∑ J : Fin n, ∑ σ : Equiv.Perm (Fin n),
              6 * ((X (σ * Equiv.swap I J) - μ) ^ 2 + (X σ - μ) ^ 2) :=
          Finset.sum_le_sum (fun I _ => Finset.sum_le_sum (fun J _ =>
            Finset.sum_le_sum (fun σ _ => hterm_le σ I J)))
        have heval : ∑ I : Fin n, ∑ J : Fin n, ∑ σ : Equiv.Perm (Fin n),
              6 * ((X (σ * Equiv.swap I J) - μ) ^ 2 + (X σ - μ) ^ 2) =
            12 * (n : ℝ) ^ 2 * ∑ σ : Equiv.Perm (Fin n), (X σ - μ) ^ 2 := by
          have hinner : ∀ I J : Fin n,
              ∑ σ : Equiv.Perm (Fin n), 6 * ((X (σ * Equiv.swap I J) - μ) ^ 2 + (X σ - μ) ^ 2) =
              12 * ∑ σ : Equiv.Perm (Fin n), (X σ - μ) ^ 2 := by
            intro I J
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
            have hsh : ∑ σ : Equiv.Perm (Fin n), (X (σ * Equiv.swap I J) - μ) ^ 2 =
                ∑ σ : Equiv.Perm (Fin n), (X σ - μ) ^ 2 :=
              Fintype.sum_equiv (Equiv.mulRight (Equiv.swap I J))
                (fun σ => (X (σ * Equiv.swap I J) - μ) ^ 2)
                (fun σ => (X σ - μ) ^ 2) (fun _ => rfl)
            rw [hsh]; ring
          rw [Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun J _ => hinner I J))]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        rw [heval] at hbd
        have := mul_le_mul_of_nonneg_left hbd (by positivity : (0 : ℝ) ≤ 1 / (4 * (n : ℝ)))
        have hsimp : 1 / (4 * (n : ℝ)) * (12 * (n : ℝ) ^ 2 * ∑ σ : Equiv.Perm (Fin n), (X σ - μ) ^ 2) =
            3 * (n : ℝ) * ∑ σ : Equiv.Perm (Fin n), (X σ - μ) ^ 2 := by
          field_simp [ne_of_gt hn_pos]; ring
        linarith
      have hdiv := div_le_div_of_nonneg_right hsum_le (le_of_lt hfac_pos)
      have hv_le_n : vX ≤ (n : ℝ) := by
        have hn1_pos : (0 : ℝ) < ((n - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
        have hc : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
        have : (n : ℝ) ^ 2 / (4 * ((n - 1 : Nat) : ℝ)) ≤ (n : ℝ) := by
          rw [div_le_iff₀ (by positivity), hc]; nlinarith
        exact le_trans hvX_ub this
      have hr : 3 * (n : ℝ) * (∑ σ : Equiv.Perm (Fin n), (X σ - μ) ^ 2) / (n.factorial : ℝ) =
          3 * (n : ℝ) * vX := by ring
      rw [hr] at hdiv
      nlinarith
  ·
      have h1 : ∑ σ : Equiv.Perm (Fin n), S σ =
          4 * (n : ℝ) * ∑ σ : Equiv.Perm (Fin n), (X σ - μ) ^ 2 := by
        have hlhs : (- 2 * (n : ℝ)) * ∑ σ : Equiv.Perm (Fin n), (X σ - μ) ^ 2 =
            ∑ I : Fin n, ∑ J : Fin n, ∑ σ : Equiv.Perm (Fin n),
              (X (σ * Equiv.swap I J) - X σ) * (X σ - μ) := by
          rw [Finset.mul_sum]
          have hstep : ∀ σ : Equiv.Perm (Fin n),
              (- 2 * (n : ℝ)) * (X σ - μ) ^ 2 =
                (∑ I : Fin n, ∑ J : Fin n, (X (σ * Equiv.swap I J) - X σ)) * (X σ - μ) := by
            intro σ; simp_rw [hswap_diff σ]; rw [hlin σ]; ring
          rw [Finset.sum_congr rfl (fun σ _ => hstep σ)]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro I _
          rw [Finset.sum_comm]
        have hsym : ∀ I J : Fin n,
            ∑ σ : Equiv.Perm (Fin n), (X (σ * Equiv.swap I J) - X σ) ^ 2 =
              - 2 * ∑ σ : Equiv.Perm (Fin n), (X (σ * Equiv.swap I J) - X σ) * (X σ - μ) := by
          intro I J
          have he := hexch (fun σ1 σ2 => (X σ2 - X σ1) * (X σ1 - μ)) I J
          have hsq : ∀ σ : Equiv.Perm (Fin n),
              (X (σ * Equiv.swap I J) - X σ) ^ 2 =
                (X (σ * Equiv.swap I J) - X σ) * (X (σ * Equiv.swap I J) - μ) -
                (X (σ * Equiv.swap I J) - X σ) * (X σ - μ) := fun σ => by ring
          rw [Finset.sum_congr rfl (fun σ _ => hsq σ), Finset.sum_sub_distrib]
          have hneg : ∑ σ : Equiv.Perm (Fin n), (X (σ * Equiv.swap I J) - X σ) * (X (σ * Equiv.swap I J) - μ) =
              - ∑ σ : Equiv.Perm (Fin n), (X (σ * Equiv.swap I J) - X σ) * (X σ - μ) := by
            rw [he, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl (fun σ _ => by ring)
          linarith
        have hSsum : ∑ σ : Equiv.Perm (Fin n), S σ =
            ∑ I : Fin n, ∑ J : Fin n, ∑ σ : Equiv.Perm (Fin n), (X (σ * Equiv.swap I J) - X σ) ^ 2 := by
          change ∑ σ : Equiv.Perm (Fin n), ∑ I : Fin n, ∑ J : Fin n, Δ σ I J ^ 2 = _
          simp_rw [← hswap_diff]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro I _
          rw [Finset.sum_comm]
        rw [hSsum, Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun J _ => hsym I J))]
        simp_rw [← Finset.mul_sum]
        rw [← hlhs]
        ring
      rw [h1, mul_div_assoc]

lemma perm_hits_S_decomp {n : Nat} (hn : 2 ≤ n) (P : Finset (Fin n × Fin n)) (σ : Equiv.Perm (Fin n)) :
    permS P σ = 2 * (n : ℝ) * permMu P + permLin P σ + 2 * permX P σ ^ 2 + 2 * permT1 P σ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let A := permA P
  let X := permX P
  let μ := permMu P
  let Δ := permDelta P
  let S := permS P
  let rA := permRA P
  let cA := permCA P
  let Lin := permLin P
  let T1 := permT1 P
  change S σ = 2 * (n : ℝ) * μ + Lin σ + 2 * X σ ^ 2 + 2 * T1 σ
  have hgo : ∀ σ : Equiv.Perm (Fin n), S σ = 2 * (n : ℝ) * μ + Lin σ + 2 * X σ ^ 2 + 2 * T1 σ := by
    intro σ
    have hA2 : ∀ i j : Fin n, A i j ^ 2 = A i j := by
      intro i j; by_cases h : (i, j) ∈ P <;> simp [A, permA, h]
    have hterm : ∀ I J : Fin n,
        Δ σ I J ^ 2 =
          A I (σ J) + A J (σ I) + A I (σ I) + A J (σ J) +
          2 * A I (σ J) * A J (σ I) -
          2 * A I (σ J) * A I (σ I) - 2 * A I (σ J) * A J (σ J) -
          2 * A J (σ I) * A I (σ I) - 2 * A J (σ I) * A J (σ J) +
          2 * A I (σ I) * A J (σ J) := by
      intro I J
      simp only [Δ, permDelta]
      have h1 := hA2 I (σ J)
      have h2 := hA2 J (σ I)
      have h3 := hA2 I (σ I)
      have h4 := hA2 J (σ J)
      nlinarith
    have hsum1 : ∑ I : Fin n, ∑ J : Fin n, A I (σ J) = (n : ℝ) * μ := by
      have : ∀ I : Fin n, ∑ J : Fin n, A I (σ J) = ∑ j : Fin n, A I j :=
        fun I => Fintype.sum_equiv σ (fun J => A I (σ J)) (fun j => A I j) (fun _ => rfl)
      rw [Finset.sum_congr rfl (fun I _ => this I)]
      simp only [μ, permMu]; field_simp [ne_of_gt hn_pos]; rfl
    have hsum2 : ∑ I : Fin n, ∑ J : Fin n, A J (σ I) = (n : ℝ) * μ := by
      rw [Finset.sum_comm]; exact hsum1
    have hsum3 : ∑ I : Fin n, ∑ J : Fin n, A I (σ I) = (n : ℝ) * X σ := by
      have : ∀ I : Fin n, ∑ _J : Fin n, A I (σ I) = (n : ℝ) * A I (σ I) := by
        intro I; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_congr rfl (fun I _ => this I), ← Finset.mul_sum]
    have hsum4 : ∑ I : Fin n, ∑ J : Fin n, A J (σ J) = (n : ℝ) * X σ := by
      rw [Finset.sum_comm]; exact hsum3
    have hsum5 : ∑ I : Fin n, ∑ J : Fin n, 2 * A I (σ J) * A I (σ I) =
        2 * ∑ I : Fin n, permRA P I * A I (σ I) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro I _
      have : ∑ J : Fin n, 2 * A I (σ J) * A I (σ I) =
          2 * (∑ J : Fin n, A I (σ J)) * A I (σ I) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [this, Fintype.sum_equiv σ (fun J => A I (σ J)) (fun j => A I j) (fun _ => rfl)]
      change 2 * permRA P I * A I (σ I) = 2 * (permRA P I * A I (σ I))
      ring
    have hsum6 : ∑ I : Fin n, ∑ J : Fin n, 2 * A I (σ J) * A J (σ J) =
        2 * ∑ J : Fin n, cA (σ J) * A J (σ J) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J _
      have : ∑ I : Fin n, 2 * A I (σ J) * A J (σ J) =
          2 * (∑ I : Fin n, A I (σ J)) * A J (σ J) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [this]
      change 2 * cA (σ J) * A J (σ J) = 2 * (cA (σ J) * A J (σ J))
      ring
    have hsum7 : ∑ I : Fin n, ∑ J : Fin n, 2 * A J (σ I) * A I (σ I) =
        2 * ∑ I : Fin n, cA (σ I) * A I (σ I) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro I _
      have : ∑ J : Fin n, 2 * A J (σ I) * A I (σ I) =
          2 * (∑ J : Fin n, A J (σ I)) * A I (σ I) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [this]
      change 2 * cA (σ I) * A I (σ I) = 2 * (cA (σ I) * A I (σ I))
      ring
    have hsum8 : ∑ I : Fin n, ∑ J : Fin n, 2 * A J (σ I) * A J (σ J) =
        2 * ∑ J : Fin n, permRA P J * A J (σ J) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J _
      have : ∑ I : Fin n, 2 * A J (σ I) * A J (σ J) =
          2 * (∑ I : Fin n, A J (σ I)) * A J (σ J) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [this, Fintype.sum_equiv σ (fun I => A J (σ I)) (fun j => A J j) (fun _ => rfl)]
      change 2 * permRA P J * A J (σ J) = 2 * (permRA P J * A J (σ J))
      ring
    have hsum9 : ∑ I : Fin n, ∑ J : Fin n, 2 * A I (σ I) * A J (σ J) = 2 * X σ ^ 2 := by
      simp only [X, permX, sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro I _
      exact Finset.sum_congr rfl (fun J _ => by ring)
    have hsumT : ∑ I : Fin n, ∑ J : Fin n, 2 * A I (σ J) * A J (σ I) = 2 * T1 σ := by
      simp only [T1, permT1, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun J _ => by ring))
    have hLin_exp : Lin σ = 2 * (n : ℝ) * X σ - 4 * ∑ I : Fin n, permRA P I * A I (σ I) -
        4 * ∑ I : Fin n, cA (σ I) * A I (σ I) := by
      simp only [Lin, permLin, X, permX]
      have h : ∀ I : Fin n, (2 * (n : ℝ) - 4 * permRA P I - 4 * cA (σ I)) * A I (σ I) =
          2 * (n : ℝ) * A I (σ I) - 4 * (permRA P I * A I (σ I)) - 4 * (cA (σ I) * A I (σ I)) :=
        fun I => by ring
      rw [Finset.sum_congr rfl (fun I _ => h I), Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [S, permS]
    rw [Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun J _ => hterm I J))]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsum1, hsum2, hsum3, hsum4, hsum5, hsum6, hsum7, hsum8, hsum9, hsumT, hLin_exp]
    ring
  exact hgo σ

lemma perm_var_min {n : Nat} (f : Equiv.Perm (Fin n) → ℝ) (c0 : ℝ) :
    (∑ σ : Equiv.Perm (Fin n), (f σ - (∑ τ, f τ) / (n.factorial : ℝ)) ^ 2) / (n.factorial : ℝ) ≤
    (∑ σ : Equiv.Perm (Fin n), (f σ - c0) ^ 2) / (n.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hgo : ∀ (f : Equiv.Perm (Fin n) → ℝ) (c0 : ℝ),
      (∑ σ : Equiv.Perm (Fin n), (f σ - (∑ τ, f τ) / (n.factorial : ℝ)) ^ 2) / (n.factorial : ℝ) ≤
      (∑ σ : Equiv.Perm (Fin n), (f σ - c0) ^ 2) / (n.factorial : ℝ) := by
    intro f c0
    set mf := (∑ τ : Equiv.Perm (Fin n), f τ) / (n.factorial : ℝ)
    have hdiff : ∑ σ : Equiv.Perm (Fin n), (f σ - c0) ^ 2 =
        (∑ σ : Equiv.Perm (Fin n), (f σ - mf) ^ 2) + (n.factorial : ℝ) * (mf - c0) ^ 2 := by
      have h1 : ∀ σ : Equiv.Perm (Fin n),
          (f σ - c0) ^ 2 = (f σ - mf) ^ 2 + 2 * (mf - c0) * (f σ - mf) + (mf - c0) ^ 2 :=
        fun σ => by ring
      have h0 : ∑ σ : Equiv.Perm (Fin n), (f σ - mf) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin, nsmul_eq_mul]
        simp only [mf]; field_simp [ne_of_gt hfac_pos]; ring
      rw [Finset.sum_congr rfl (fun σ _ => h1 σ), Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, h0, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [hdiff]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (mf - c0)]) (le_of_lt hfac_pos)
  exact hgo f c0

lemma perm_hits_VLin {n : Nat} (hn100 : 100 ≤ n) (P : Finset (Fin n × Fin n)) :
    let mLin := (∑ τ : Equiv.Perm (Fin n), permLin P τ) / (n.factorial : ℝ)
    (∑ σ : Equiv.Perm (Fin n), (permLin P σ - mLin) ^ 2) / (n.factorial : ℝ) ≤ 100 * (n : ℝ) ^ 3 := by
  intro mLin
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  let A := permA P
  let rA := permRA P
  let cA := permCA P
  let Lin := permLin P
  change (∑ σ : Equiv.Perm (Fin n), (Lin σ - mLin) ^ 2) / (n.factorial : ℝ) ≤ 100 * (n : ℝ) ^ 3
  let FL : Fin n → Fin n → ℝ := fun i j => (2 * (n : ℝ) - 4 * rA i - 4 * cA j) * A i j
  have hH := hoeffding_var (by omega : 2 ≤ n) FL
  have hFL_bd : ∀ i j : Fin n, |FL i j| ≤ 8 * (n : ℝ) := by
    intro i j
    have hr1 : 0 ≤ rA i ∧ rA i ≤ (n : ℝ) := by
      constructor
      · exact Finset.sum_nonneg (fun k _ => by by_cases h : (i, k) ∈ P <;> simp [A, permA, h])
      · calc
          rA i ≤ ∑ _k : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun k _ => by by_cases h : (i, k) ∈ P <;> simp [A, permA, h])
          _ = (n : ℝ) := by simp
    have hc1 : 0 ≤ cA j ∧ cA j ≤ (n : ℝ) := by
      constructor
      · exact Finset.sum_nonneg (fun k _ => by by_cases h : (k, j) ∈ P <;> simp [A, permA, h])
      · calc
          cA j ≤ ∑ _k : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun k _ => by by_cases h : (k, j) ∈ P <;> simp [A, permA, h])
          _ = (n : ℝ) := by simp
    have hA1 : 0 ≤ A i j ∧ A i j ≤ 1 := by by_cases h : (i, j) ∈ P <;> simp [A, permA, h]
    simp only [FL, abs_mul]
    calc
      |2 * (n : ℝ) - 4 * rA i - 4 * cA j| * |A i j|
        ≤ (8 * (n : ℝ)) * 1 := by
          apply mul_le_mul _ (by rw [abs_of_nonneg hA1.1]; exact hA1.2) (abs_nonneg _) (by positivity)
          rw [abs_le]; constructor <;> linarith
      _ = 8 * (n : ℝ) := mul_one _
  have hmean_eq : (∑ i : Fin n, ∑ j : Fin n, FL i j) / (n : ℝ) = mLin := by
    have h1 : ∑ σ : Equiv.Perm (Fin n), Lin σ =
        ((n.factorial : ℝ) / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, FL i j := by
      have hLin_FL : ∀ σ : Equiv.Perm (Fin n), Lin σ = ∑ i : Fin n, FL i (σ i) := fun _ => rfl
      simp_rw [hLin_FL]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin n) => σ i)
        (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hcon : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => σ i = j),
          FL i (σ i) = FL i j := fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hnat : (n : ℝ) * (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun σ => σ i = j)).card : ℝ) = (n.factorial : ℝ) := by
        exact_mod_cast card_perm_eval_eq i j
      exact eq_div_of_mul_eq (ne_of_gt hn_pos) (by linarith)
    have hm_eq : mLin = (∑ σ : Equiv.Perm (Fin n), Lin σ) / (n.factorial : ℝ) := rfl
    rw [hm_eq, h1]
    field_simp [ne_of_gt hfac_pos, ne_of_gt hn_pos]
  have hsum_sq : ∑ i : Fin n, ∑ j : Fin n, (FL i j - mLin / (n : ℝ)) ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, FL i j ^ 2 := by
    have hexp : ∑ i : Fin n, ∑ j : Fin n, (FL i j - mLin / (n : ℝ)) ^ 2 =
        (∑ i : Fin n, ∑ j : Fin n, FL i j ^ 2) - (n : ℝ) ^ 2 * (mLin / (n : ℝ)) ^ 2 := by
      have htot : ∑ i : Fin n, ∑ j : Fin n, FL i j = (n : ℝ) * mLin := by
        rw [← hmean_eq]; field_simp [ne_of_gt hn_pos]
      have h1 : ∀ i j : Fin n, (FL i j - mLin / (n : ℝ)) ^ 2 =
          FL i j ^ 2 - 2 * (mLin / (n : ℝ)) * FL i j + (mLin / (n : ℝ)) ^ 2 := fun i j => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, htot]
      field_simp [ne_of_gt hn_pos]; ring
    nlinarith [sq_nonneg (mLin / (n : ℝ))]
  have htot_le : ∑ i : Fin n, ∑ j : Fin n, FL i j ^ 2 ≤ 64 * (n : ℝ) ^ 4 := by
    calc
      ∑ i : Fin n, ∑ j : Fin n, FL i j ^ 2
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, (8 * (n : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro j _
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hFL_bd i j) 2
      _ = 64 * (n : ℝ) ^ 4 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hn1_pos : (0 : ℝ) < ((n - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hVeq : (∑ σ : Equiv.Perm (Fin n), (Lin σ - mLin) ^ 2) / (n.factorial : ℝ) ≤
      (64 * (n : ℝ) ^ 4) / ((n - 1 : Nat) : ℝ) := by
    have h1 := hH.1
    have h2 := hH.2
    rw [hmean_eq] at h1 h2
    change (∑ σ : Equiv.Perm (Fin n), (Lin σ - mLin) ^ 2) / (n.factorial : ℝ) = _ at h1
    rw [h1]
    exact div_le_div_of_nonneg_right (le_trans h2 (le_trans hsum_sq htot_le)) (le_of_lt hn1_pos)
  have hdiv_le : (64 * (n : ℝ) ^ 4) / ((n - 1 : Nat) : ℝ) ≤ 100 * (n : ℝ) ^ 3 := by
    rw [div_le_iff₀ hn1_pos]
    have hc : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    rw [hc]
    nlinarith [pow_pos hn_pos 3]
  exact le_trans hVeq hdiv_le

lemma perm_hits_VX2 {n : Nat} (hn100 : 100 ≤ n) (P : Finset (Fin n × Fin n)) :
    let mX2 := (∑ τ : Equiv.Perm (Fin n), permX P τ ^ 2) / (n.factorial : ℝ)
    (∑ σ : Equiv.Perm (Fin n), (permX P σ ^ 2 - mX2) ^ 2) / (n.factorial : ℝ) ≤ 20 * (n : ℝ) ^ 3 := by
  intro mX2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  let A := permA P
  let X := permX P
  let μ := permMu P
  let vX := permVar P
  have hvX_ub : vX ≤ (n : ℝ) ^ 2 / (4 * ((n - 1 : Nat) : ℝ)) := perm_hits_var_ub (by omega) P
  have hEX4 := (perm_hits_EX4_ES hn100 P).1
  have hvar_min := @perm_var_min n
  change (∑ σ : Equiv.Perm (Fin n), (X σ ^ 2 - mX2) ^ 2) / (n.factorial : ℝ) ≤ 20 * (n : ℝ) ^ 3
  have h1 := hvar_min (fun σ => X σ ^ 2) (μ ^ 2)
  have hbd : (∑ σ : Equiv.Perm (Fin n), (X σ ^ 2 - μ ^ 2) ^ 2) / (n.factorial : ℝ) ≤
      2 * ((∑ σ : Equiv.Perm (Fin n), (X σ - μ) ^ 4) / (n.factorial : ℝ)) +
      8 * μ ^ 2 * vX := by
    have hpt : ∀ σ : Equiv.Perm (Fin n),
        (X σ ^ 2 - μ ^ 2) ^ 2 ≤ 2 * (X σ - μ) ^ 4 + 8 * μ ^ 2 * (X σ - μ) ^ 2 := by
      intro σ
      have : X σ ^ 2 - μ ^ 2 = (X σ - μ) ^ 2 + 2 * μ * (X σ - μ) := by ring
      rw [this]
      nlinarith [sq_nonneg ((X σ - μ) ^ 2 - 2 * μ * (X σ - μ))]
    have hs := Finset.sum_le_sum (fun σ (_ : σ ∈ Finset.univ) => hpt σ)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    have hd := div_le_div_of_nonneg_right hs (le_of_lt hfac_pos)
    rw [add_div] at hd
    have hr1 : 2 * (∑ σ : Equiv.Perm (Fin n), (X σ - μ) ^ 4) / (n.factorial : ℝ) =
        2 * ((∑ σ : Equiv.Perm (Fin n), (X σ - μ) ^ 4) / (n.factorial : ℝ)) := by ring
    have hr2 : 8 * μ ^ 2 * (∑ σ : Equiv.Perm (Fin n), (X σ - μ) ^ 2) / (n.factorial : ℝ) =
        8 * μ ^ 2 * vX := by ring
    linarith
  have hμ_le : 0 ≤ μ ∧ μ ≤ (n : ℝ) := by
    constructor
    · apply div_nonneg _ (le_of_lt hn_pos)
      exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => by by_cases h : (i, j) ∈ P <;> simp [A, permA, h]))
    · rw [div_le_iff₀ hn_pos]
      calc
        ∑ i : Fin n, ∑ j : Fin n, A i j ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => by by_cases h : (i, j) ∈ P <;> simp [A, permA, h]))
        _ = (n : ℝ) * (n : ℝ) := by simp [Finset.sum_const]
  have hv_le_n : vX ≤ (n : ℝ) := by
    have hn1_pos : (0 : ℝ) < ((n - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hc : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    have : (n : ℝ) ^ 2 / (4 * ((n - 1 : Nat) : ℝ)) ≤ (n : ℝ) := by
      rw [div_le_iff₀ (by positivity), hc]; nlinarith
    exact le_trans hvX_ub this
  have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
  have hμsq : μ ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
  have h8 : 8 * μ ^ 2 * vX ≤ 8 * (n : ℝ) ^ 3 := by nlinarith
  have h6 : 2 * (3 * (n : ℝ) ^ 2) ≤ 6 * (n : ℝ) ^ 3 := by nlinarith
  have hEX4' : (∑ σ : Equiv.Perm (Fin n), (X σ - μ) ^ 4) / (n.factorial : ℝ) ≤ 3 * (n : ℝ) ^ 2 := hEX4
  have hn3 : 0 ≤ (n : ℝ) ^ 3 := pow_nonneg (le_of_lt hn_pos) 3
  exact le_trans h1 (le_trans hbd (by linarith only [hEX4', h8, h6, hn3]))

lemma perm_hits_VT1 {n : Nat} (hn100 : 100 ≤ n) (P : Finset (Fin n × Fin n)) :
    let mT1 := (∑ τ : Equiv.Perm (Fin n), permT1 P τ) / (n.factorial : ℝ)
    (∑ σ : Equiv.Perm (Fin n), (permT1 P σ - mT1) ^ 2) / (n.factorial : ℝ) ≤ 20 * (n : ℝ) ^ 3 := by
  intro mT1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  let A := permA P
  let T1 := permT1 P
  change (∑ σ : Equiv.Perm (Fin n), (T1 σ - mT1) ^ 2) / (n.factorial : ℝ) ≤ 20 * (n : ℝ) ^ 3
  have hvar_eq : (∑ σ : Equiv.Perm (Fin n), (T1 σ - mT1) ^ 2) / (n.factorial : ℝ) =
      (∑ σ : Equiv.Perm (Fin n), T1 σ ^ 2) / (n.factorial : ℝ) - mT1 ^ 2 := by
    have h1 : ∑ σ : Equiv.Perm (Fin n), (T1 σ - mT1) ^ 2 =
        (∑ σ : Equiv.Perm (Fin n), T1 σ ^ 2) - (n.factorial : ℝ) * mT1 ^ 2 := by
      have hpt : ∀ σ : Equiv.Perm (Fin n), (T1 σ - mT1) ^ 2 =
          T1 σ ^ 2 - 2 * mT1 * T1 σ + mT1 ^ 2 := fun σ => by ring
      have htot : ∑ σ : Equiv.Perm (Fin n), T1 σ = (n.factorial : ℝ) * mT1 := by
        have hm_eq : mT1 = (∑ τ : Equiv.Perm (Fin n), T1 τ) / (n.factorial : ℝ) := rfl
        rw [hm_eq]; field_simp [ne_of_gt hfac_pos]
      rw [Finset.sum_congr rfl (fun σ _ => hpt σ), Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, htot, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [h1, sub_div]
    congr 1
    field_simp [ne_of_gt hfac_pos]
  rw [hvar_eq]
  let g4 : Fin n × Fin n → Equiv.Perm (Fin n) → ℝ := fun p σ => A p.1 (σ p.2) * A p.2 (σ p.1)
  have hT1_eq : ∀ σ, T1 σ = ∑ p : Fin n × Fin n, g4 p σ := fun σ => by
    simp only [T1, permT1, g4, Fintype.sum_prod_type]; rfl
  have hcov_sum : (∑ σ : Equiv.Perm (Fin n), T1 σ ^ 2) / (n.factorial : ℝ) - mT1 ^ 2 =
      ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
        ((∑ σ : Equiv.Perm (Fin n), g4 p σ * g4 q σ) / (n.factorial : ℝ) -
          ((∑ σ : Equiv.Perm (Fin n), g4 p σ) / (n.factorial : ℝ)) *
          ((∑ σ : Equiv.Perm (Fin n), g4 q σ) / (n.factorial : ℝ))) := by
    have h1 : (∑ σ : Equiv.Perm (Fin n), T1 σ ^ 2) / (n.factorial : ℝ) =
        ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
          (∑ σ : Equiv.Perm (Fin n), g4 p σ * g4 q σ) / (n.factorial : ℝ) := by
      have hsq : ∀ σ, T1 σ ^ 2 = ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, g4 p σ * g4 q σ := by
        intro σ; rw [hT1_eq σ, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun σ _ => hsq σ), Finset.sum_comm, sum_div_eq]
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.sum_comm, sum_div_eq]
    have h2 : mT1 ^ 2 = ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
        ((∑ σ : Equiv.Perm (Fin n), g4 p σ) / (n.factorial : ℝ)) *
        ((∑ σ : Equiv.Perm (Fin n), g4 q σ) / (n.factorial : ℝ)) := by
      have hm : mT1 = ∑ p : Fin n × Fin n, (∑ σ : Equiv.Perm (Fin n), g4 p σ) / (n.factorial : ℝ) := by
        have hm0 : mT1 = (∑ τ : Equiv.Perm (Fin n), T1 τ) / (n.factorial : ℝ) := rfl
        rw [hm0, Finset.sum_congr rfl (fun τ _ => hT1_eq τ), Finset.sum_comm, sum_div_eq]
      rw [hm, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun p _ => (Finset.sum_sub_distrib _ _).symm)
  rw [hcov_sum]
  have hg4_01 : ∀ p σ, 0 ≤ g4 p σ ∧ g4 p σ ≤ 1 := by
    intro p σ
    have h1 : 0 ≤ A p.1 (σ p.2) ∧ A p.1 (σ p.2) ≤ 1 := by by_cases h : (p.1, σ p.2) ∈ P <;> simp [A, permA, h]
    have h2 : 0 ≤ A p.2 (σ p.1) ∧ A p.2 (σ p.1) ≤ 1 := by by_cases h : (p.2, σ p.1) ∈ P <;> simp [A, permA, h]
    exact ⟨mul_nonneg h1.1 h2.1, by nlinarith⟩
  have hcov_triv : ∀ p q : Fin n × Fin n,
      (∑ σ : Equiv.Perm (Fin n), g4 p σ * g4 q σ) / (n.factorial : ℝ) -
        ((∑ σ : Equiv.Perm (Fin n), g4 p σ) / (n.factorial : ℝ)) *
        ((∑ σ : Equiv.Perm (Fin n), g4 q σ) / (n.factorial : ℝ)) ≤ 1 := by
    intro p q
    have h1 : (∑ σ : Equiv.Perm (Fin n), g4 p σ * g4 q σ) / (n.factorial : ℝ) ≤ 1 := by
      rw [div_le_one hfac_pos]
      calc
        ∑ σ : Equiv.Perm (Fin n), g4 p σ * g4 q σ ≤ ∑ _σ : Equiv.Perm (Fin n), (1 : ℝ) :=
          Finset.sum_le_sum (fun σ _ => by nlinarith [hg4_01 p σ, hg4_01 q σ])
        _ = (n.factorial : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h2 : 0 ≤ ((∑ σ : Equiv.Perm (Fin n), g4 p σ) / (n.factorial : ℝ)) *
        ((∑ σ : Equiv.Perm (Fin n), g4 q σ) / (n.factorial : ℝ)) :=
      mul_nonneg (div_nonneg (Finset.sum_nonneg (fun σ _ => (hg4_01 p σ).1)) (le_of_lt hfac_pos))
        (div_nonneg (Finset.sum_nonneg (fun σ _ => (hg4_01 q σ).1)) (le_of_lt hfac_pos))
    linarith
  have hcov_disj : ∀ p q : Fin n × Fin n, [p.1, p.2, q.1, q.2].Nodup →
      (∑ σ : Equiv.Perm (Fin n), g4 p σ * g4 q σ) / (n.factorial : ℝ) -
        ((∑ σ : Equiv.Perm (Fin n), g4 p σ) / (n.factorial : ℝ)) *
        ((∑ σ : Equiv.Perm (Fin n), g4 q σ) / (n.factorial : ℝ)) ≤ 8 / (n : ℝ) := by
    intro p q hnod
    have hnod' := hnod
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true, ← ne_eq] at hnod'
    rcases hnod' with ⟨⟨hp12, hp1q1, hp1q2⟩, ⟨hp2q1, hp2q2⟩, hq12⟩
    set N2 : ℝ := (n : ℝ) * ((n - 1 : Nat) : ℝ)
    set N4 : ℝ := (n : ℝ) * ((n - 1 : Nat) : ℝ) * ((n - 2 : Nat) : ℝ) * ((n - 3 : Nat) : ℝ)
    have hN2_pos : 0 < N2 := by
      have : (0 : ℝ) < ((n - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      positivity
    have hN4_pos : 0 < N4 := by
      have h1 : (0 : ℝ) < ((n - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have h2 : (0 : ℝ) < ((n - 2 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2)
      have h3 : (0 : ℝ) < ((n - 3 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < n - 3)
      positivity
    let Q4 := (Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).filter
      (fun t => [t.1, t.2.1, t.2.2.1, t.2.2.2].Nodup)
    let Q2 := (Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).filter
      (fun t => t.1 ≠ t.2.1 ∧ t.2.2.1 ≠ t.2.2.2)
    have hQ4_sub : Q4 ⊆ Q2 := by
      intro t ht
      simp only [Q4, Q2, Finset.mem_filter, Finset.mem_univ, true_and, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
        not_false_eq_true, ← ne_eq] at ht ⊢
      exact ⟨ht.1.1, ht.2.2⟩
    let val4 : Fin n × Fin n × Fin n × Fin n → ℝ :=
      fun t => A p.1 t.2.1 * A p.2 t.1 * (A q.1 t.2.2.2 * A q.2 t.2.2.1)
    have hval4_01 : ∀ t, 0 ≤ val4 t ∧ val4 t ≤ 1 := by
      intro t
      have h1 : 0 ≤ A p.1 t.2.1 ∧ A p.1 t.2.1 ≤ 1 := by by_cases h : (p.1, t.2.1) ∈ P <;> simp [A, permA, h]
      have h2 : 0 ≤ A p.2 t.1 ∧ A p.2 t.1 ≤ 1 := by by_cases h : (p.2, t.1) ∈ P <;> simp [A, permA, h]
      have h3 : 0 ≤ A q.1 t.2.2.2 ∧ A q.1 t.2.2.2 ≤ 1 := by by_cases h : (q.1, t.2.2.2) ∈ P <;> simp [A, permA, h]
      have h4 : 0 ≤ A q.2 t.2.2.1 ∧ A q.2 t.2.2.1 ≤ 1 := by by_cases h : (q.2, t.2.2.1) ∈ P <;> simp [A, permA, h]
      exact ⟨mul_nonneg (mul_nonneg h1.1 h2.1) (mul_nonneg h3.1 h4.1),
        mul_le_one₀ (mul_le_one₀ h1.2 h2.1 h2.2) (mul_nonneg h3.1 h4.1) (mul_le_one₀ h3.2 h4.1 h4.2)⟩
    have hE4 : (∑ σ : Equiv.Perm (Fin n), g4 p σ * g4 q σ) / (n.factorial : ℝ) =
        Q4.sum val4 / N4 := by
      have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          (σ p.1, σ p.2, σ q.1, σ q.2) ∈ Q4 := by
        intro σ _
        simp only [Q4, Finset.mem_filter, Finset.mem_univ, true_and, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
          not_false_eq_true, ← ne_eq]
        exact ⟨⟨fun h => hp12 (σ.injective h), fun h => hp1q1 (σ.injective h),
          fun h => hp1q2 (σ.injective h)⟩,
          ⟨fun h => hp2q1 (σ.injective h), fun h => hp2q2 (σ.injective h)⟩,
          fun h => hq12 (σ.injective h)⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfib : ∀ t ∈ Q4,
          ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ => (σ p.1, σ p.2, σ q.1, σ q.2) = t)).sum (fun σ => g4 p σ * g4 q σ) =
          ((n.factorial : ℝ) / N4) * val4 t := by
        intro t ht
        have htnod : [t.1, t.2.1, t.2.2.1, t.2.2.2].Nodup := (Finset.mem_filter.mp ht).2
        have hcon : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ => (σ p.1, σ p.2, σ q.1, σ q.2) = t), g4 p σ * g4 q σ = val4 t := by
          intro σ hσ
          have heq := (Finset.mem_filter.mp hσ).2
          have e1 : σ p.1 = t.1 := congrArg Prod.fst heq
          have e2 : σ p.2 = t.2.1 := congrArg (fun x => x.2.1) heq
          have e3 : σ q.1 = t.2.2.1 := congrArg (fun x => x.2.2.1) heq
          have e4 : σ q.2 = t.2.2.2 := congrArg (fun x => x.2.2.2) heq
          simp only [g4, val4, e1, e2, e3, e4]
        rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hfeq : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ => (σ p.1, σ p.2, σ q.1, σ q.2) = t) =
            (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ => σ p.1 = t.1 ∧ σ p.2 = t.2.1 ∧ σ q.1 = t.2.2.1 ∧ σ q.2 = t.2.2.2) := by
          ext σ; simp [Prod.ext_iff]
        rw [hfeq]
        have hnat : N4 * (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ => σ p.1 = t.1 ∧ σ p.2 = t.2.1 ∧ σ q.1 = t.2.2.1 ∧ σ q.2 = t.2.2.2)).card : ℝ) =
            (n.factorial : ℝ) := by
          simp only [N4]; exact_mod_cast card_perm_eval_four hnod htnod
        exact eq_div_of_mul_eq (ne_of_gt hN4_pos) (by linarith)
      rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
      field_simp [ne_of_gt hfac_pos, ne_of_gt hN4_pos]
    have hE2_one : ∀ r : Fin n × Fin n, r.1 ≠ r.2 →
        (∑ σ : Equiv.Perm (Fin n), g4 r σ) / (n.factorial : ℝ) =
          ((Finset.univ : Finset (Fin n × Fin n)).filter (fun t => t.1 ≠ t.2)).sum
            (fun t => A r.1 t.2 * A r.2 t.1) / N2 := by
      intro r hr
      let P2 := (Finset.univ : Finset (Fin n × Fin n)).filter (fun t => t.1 ≠ t.2)
      have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), (σ r.1, σ r.2) ∈ P2 :=
        fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hr (σ.injective h)⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfib : ∀ t ∈ P2,
          ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ => (σ r.1, σ r.2) = t)).sum (fun σ => g4 r σ) =
          ((n.factorial : ℝ) / N2) * (A r.1 t.2 * A r.2 t.1) := by
        intro t ht
        have hne : t.1 ≠ t.2 := (Finset.mem_filter.mp ht).2
        have hcon : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ => (σ r.1, σ r.2) = t), g4 r σ = A r.1 t.2 * A r.2 t.1 := by
          intro σ hσ
          have heq := (Finset.mem_filter.mp hσ).2
          simp only [g4]
          rw [show σ r.1 = t.1 from congrArg Prod.fst heq,
            show σ r.2 = t.2 from congrArg Prod.snd heq]
        rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hfeq : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ => (σ r.1, σ r.2) = t) =
            (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ => σ r.1 = t.1 ∧ σ r.2 = t.2) := by
          ext σ; simp [Prod.ext_iff]
        rw [hfeq]
        have hnat : N2 * (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ => σ r.1 = t.1 ∧ σ r.2 = t.2)).card : ℝ) = (n.factorial : ℝ) := by
          simp only [N2]; exact_mod_cast card_perm_eval_two hr hne
        exact eq_div_of_mul_eq (ne_of_gt hN2_pos) (by linarith)
      rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
      simp only [P2]
      field_simp [ne_of_gt hfac_pos, ne_of_gt hN2_pos]
    have hE2_prod : ((∑ σ : Equiv.Perm (Fin n), g4 p σ) / (n.factorial : ℝ)) *
        ((∑ σ : Equiv.Perm (Fin n), g4 q σ) / (n.factorial : ℝ)) =
        Q2.sum val4 / (N2 ^ 2) := by
      rw [hE2_one p hp12, hE2_one q hq12, div_mul_div_comm, ← sq]
      congr 1
      let P2 := (Finset.univ : Finset (Fin n × Fin n)).filter (fun t => t.1 ≠ t.2)
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      apply Finset.sum_bij (fun x _ => (x.1.1, x.1.2, x.2.1, x.2.2))
      · intro x hx
        simp only [Finset.mem_product, P2, Q2, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx
      · intro x1 _ x2 _ heq
        rcases x1 with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
        rcases x2 with ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl, rfl⟩
        rfl
      · intro t ht
        simp only [Q2, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact ⟨((t.1, t.2.1), (t.2.2.1, t.2.2.2)),
          by simp only [Finset.mem_product, P2, Finset.mem_filter, Finset.mem_univ, true_and]; exact ht, rfl⟩
      · intro x _; rfl
    have hQ2_card : (Q2.card : ℝ) = N2 ^ 2 := by
      let P2 := (Finset.univ : Finset (Fin n × Fin n)).filter (fun t => t.1 ≠ t.2)
      have hP2_card : (P2.card : ℝ) = N2 := by
        have h1 : P2.card = n * (n - 1) := by
          have htot : P2.card + ((Finset.univ : Finset (Fin n × Fin n)).filter (fun t => t.1 = t.2)).card = n * n := by
            have hd : Disjoint P2 ((Finset.univ : Finset (Fin n × Fin n)).filter (fun t => t.1 = t.2)) := by
              rw [Finset.disjoint_left]; intro t h1 h2
              exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
            have hu : P2 ∪ (Finset.univ : Finset (Fin n × Fin n)).filter (fun t => t.1 = t.2) = Finset.univ := by
              ext t; simp only [P2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
            rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
          have hdiag : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun t => t.1 = t.2)).card = n := by
            have hbij : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun t => t.1 = t.2)).card =
                (Finset.univ : Finset (Fin n)).card := by
              symm
              apply Finset.card_bij (fun i _ => (i, i))
              · intro i _; simp
              · intro i1 _ i2 _ heq; exact congrArg Prod.fst heq
              · intro t ht
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
                exact ⟨t.1, Finset.mem_univ _, Prod.ext rfl ht⟩
            rw [hbij, Finset.card_univ, Fintype.card_fin]
          have hmul : n * (n - 1) + n = n * n := by
            cases n with | zero => simp | succ k => simp; ring
          omega
        simp only [N2]; exact_mod_cast h1
      have hQ2_bij : Q2.card = (P2 ×ˢ P2).card := by
        symm
        apply Finset.card_bij (fun x _ => (x.1.1, x.1.2, x.2.1, x.2.2))
        · intro x hx
          simp only [Finset.mem_product, P2, Q2, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx
        · intro x1 _ x2 _ heq
          rcases x1 with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
          rcases x2 with ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl, rfl⟩
          rfl
        · intro t ht
          simp only [Q2, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact ⟨((t.1, t.2.1), (t.2.2.1, t.2.2.2)),
            by simp only [Finset.mem_product, P2, Finset.mem_filter, Finset.mem_univ, true_and]; exact ht, rfl⟩
      rw [hQ2_bij, Finset.card_product, Nat.cast_mul, hP2_card, sq]
    have hsum_le : Q4.sum val4 ≤ Q2.sum val4 :=
      Finset.sum_le_sum_of_subset_of_nonneg hQ4_sub (fun t _ _ => (hval4_01 t).1)
    have hQ2_sum_le : Q2.sum val4 ≤ N2 ^ 2 := by
      calc
        Q2.sum val4 ≤ Q2.sum (fun _ => (1 : ℝ)) := Finset.sum_le_sum (fun t _ => (hval4_01 t).2)
        _ = (Q2.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = N2 ^ 2 := hQ2_card
    have hN4_le : N4 ≤ N2 ^ 2 := by
      have h1 : ((n - 2 : Nat) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 2 ≤ n)
      have h2 : ((n - 3 : Nat) : ℝ) ≤ ((n - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : n - 3 ≤ n - 1)
      have hnn1 : (0 : ℝ) ≤ ((n - 2 : Nat) : ℝ) := Nat.cast_nonneg _
      have hnn2 : (0 : ℝ) ≤ ((n - 3 : Nat) : ℝ) := Nat.cast_nonneg _
      simp only [N4, N2, sq]
      nlinarith [mul_le_mul h1 h2 hnn2 (le_of_lt hn_pos)]
    rw [hE4, hE2_prod]
    calc
      Q4.sum val4 / N4 - Q2.sum val4 / N2 ^ 2
        ≤ Q2.sum val4 / N4 - Q2.sum val4 / N2 ^ 2 :=
          sub_le_sub_right (div_le_div_of_nonneg_right hsum_le (le_of_lt hN4_pos)) _
      _ = Q2.sum val4 * (1 / N4 - 1 / N2 ^ 2) := by ring
      _ ≤ N2 ^ 2 * (1 / N4 - 1 / N2 ^ 2) := by
          have hdiff_nn : 0 ≤ 1 / N4 - 1 / N2 ^ 2 := by
            rw [sub_nonneg]
            exact one_div_le_one_div_of_le hN4_pos hN4_le
          exact mul_le_mul_of_nonneg_right hQ2_sum_le hdiff_nn
      _ = N2 ^ 2 / N4 - 1 := by field_simp [ne_of_gt hN2_pos, ne_of_gt hN4_pos]
      _ ≤ 8 / (n : ℝ) := by
          have hc1 : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
          have hc2 : ((n - 2 : Nat) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ n)]; simp
          have hc3 : ((n - 3 : Nat) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega : 3 ≤ n)]; simp
          have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
          rw [sub_le_iff_le_add, div_le_iff₀ hN4_pos]
          simp only [N2, N4, hc1, hc2, hc3]
          have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
          field_simp [hne]
          nlinarith [pow_pos hn_pos 3]
  set Bad := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter
    (fun x => ¬ [x.1.1, x.1.2, x.2.1, x.2.2].Nodup)
  have hBad_card : Bad.card ≤ 6 * n ^ 3 := by
    let B1 := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter (fun x => x.1.1 = x.1.2)
    let B2 := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter (fun x => x.1.1 = x.2.1)
    let B3 := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter (fun x => x.1.1 = x.2.2)
    let B4 := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter (fun x => x.1.2 = x.2.1)
    let B5 := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter (fun x => x.1.2 = x.2.2)
    let B6 := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter (fun x => x.2.1 = x.2.2)
    have hsub : Bad ⊆ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 := by
      intro x hx
      simp only [Bad, B1, B2, B3, B4, B5, B6, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, List.nodup_nil, and_true] at hx ⊢
      tauto
    have hcard3 : ∀ (f : Fin n × Fin n × Fin n → (Fin n × Fin n) × (Fin n × Fin n))
        (S0 : Finset ((Fin n × Fin n) × (Fin n × Fin n))),
        (∀ x ∈ S0, ∃ y, f y = x) → S0.card ≤ n ^ 3 := by
      intro f S0 hsurj
      have hsubf : S0 ⊆ (Finset.univ : Finset (Fin n × Fin n × Fin n)).image f := by
        intro x hx
        rcases hsurj x hx with ⟨y, rfl⟩
        exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
      calc
        S0.card ≤ ((Finset.univ : Finset (Fin n × Fin n × Fin n)).image f).card := Finset.card_le_card hsubf
        _ ≤ (Finset.univ : Finset (Fin n × Fin n × Fin n)).card := Finset.card_image_le
        _ = n ^ 3 := by simp [pow_succ, mul_assoc]
    have hc1 : B1.card ≤ n ^ 3 := hcard3 (fun y => ((y.1, y.1), (y.2.1, y.2.2))) B1
      (fun x hx => ⟨(x.1.1, x.2.1, x.2.2), by have h := (Finset.mem_filter.mp hx).2; ext <;> simp [h]⟩)
    have hc2 : B2.card ≤ n ^ 3 := hcard3 (fun y => ((y.1, y.2.1), (y.1, y.2.2))) B2
      (fun x hx => ⟨(x.1.1, x.1.2, x.2.2), by have h := (Finset.mem_filter.mp hx).2; ext <;> simp [h]⟩)
    have hc3 : B3.card ≤ n ^ 3 := hcard3 (fun y => ((y.1, y.2.1), (y.2.2, y.1))) B3
      (fun x hx => ⟨(x.1.1, x.1.2, x.2.1), by have h := (Finset.mem_filter.mp hx).2; ext <;> simp [h]⟩)
    have hc4 : B4.card ≤ n ^ 3 := hcard3 (fun y => ((y.1, y.2.1), (y.2.1, y.2.2))) B4
      (fun x hx => ⟨(x.1.1, x.1.2, x.2.2), by have h := (Finset.mem_filter.mp hx).2; ext <;> simp [h]⟩)
    have hc5 : B5.card ≤ n ^ 3 := hcard3 (fun y => ((y.1, y.2.1), (y.2.2, y.2.1))) B5
      (fun x hx => ⟨(x.1.1, x.1.2, x.2.1), by have h := (Finset.mem_filter.mp hx).2; ext <;> simp [h]⟩)
    have hc6 : B6.card ≤ n ^ 3 := hcard3 (fun y => ((y.1, y.2.1), (y.2.2, y.2.2))) B6
      (fun x hx => ⟨(x.1.1, x.1.2, x.2.1), by have h := (Finset.mem_filter.mp hx).2; ext <;> simp [h]⟩)
    have hu := Finset.card_le_card hsub
    have hu1 := Finset.card_union_le (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5) B6
    have hu2 := Finset.card_union_le (B1 ∪ B2 ∪ B3 ∪ B4) B5
    have hu3 := Finset.card_union_le (B1 ∪ B2 ∪ B3) B4
    have hu4 := Finset.card_union_le (B1 ∪ B2) B3
    have hu5 := Finset.card_union_le B1 B2
    omega
  have hsum_all : (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      ((∑ σ : Equiv.Perm (Fin n), g4 p σ * g4 q σ) / (n.factorial : ℝ) -
        ((∑ σ : Equiv.Perm (Fin n), g4 p σ) / (n.factorial : ℝ)) *
        ((∑ σ : Equiv.Perm (Fin n), g4 q σ) / (n.factorial : ℝ)))) ≤
      (∑ x : (Fin n × Fin n) × (Fin n × Fin n),
        if x ∈ Bad then (1 : ℝ) else 8 / (n : ℝ)) := by
    have hprod_eq : (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
        ((∑ σ : Equiv.Perm (Fin n), g4 p σ * g4 q σ) / (n.factorial : ℝ) -
          ((∑ σ : Equiv.Perm (Fin n), g4 p σ) / (n.factorial : ℝ)) *
          ((∑ σ : Equiv.Perm (Fin n), g4 q σ) / (n.factorial : ℝ)))) =
        ∑ x : (Fin n × Fin n) × (Fin n × Fin n),
          ((∑ σ : Equiv.Perm (Fin n), g4 x.1 σ * g4 x.2 σ) / (n.factorial : ℝ) -
            ((∑ σ : Equiv.Perm (Fin n), g4 x.1 σ) / (n.factorial : ℝ)) *
            ((∑ σ : Equiv.Perm (Fin n), g4 x.2 σ) / (n.factorial : ℝ))) :=
      (Fintype.sum_prod_type (fun x : (Fin n × Fin n) × (Fin n × Fin n) =>
        (∑ σ : Equiv.Perm (Fin n), g4 x.1 σ * g4 x.2 σ) / (n.factorial : ℝ) -
          ((∑ σ : Equiv.Perm (Fin n), g4 x.1 σ) / (n.factorial : ℝ)) *
          ((∑ σ : Equiv.Perm (Fin n), g4 x.2 σ) / (n.factorial : ℝ)))).symm
    rw [hprod_eq]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : x ∈ Bad
    · rw [if_pos hx]; exact hcov_triv x.1 x.2
    · rw [if_neg hx]
      have hnod : [x.1.1, x.1.2, x.2.1, x.2.2].Nodup := by
        by_contra h
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact hcov_disj x.1 x.2 hnod
  have hrhs : ∑ x : (Fin n × Fin n) × (Fin n × Fin n),
      (if x ∈ Bad then (1 : ℝ) else 8 / (n : ℝ)) ≤ 20 * (n : ℝ) ^ 3 := by
    have h1 : ∀ x : (Fin n × Fin n) × (Fin n × Fin n),
        (if x ∈ Bad then (1 : ℝ) else 8 / (n : ℝ)) ≤
        (if x ∈ Bad then (1 : ℝ) else 0) + 8 / (n : ℝ) := by
      intro x; by_cases hx : x ∈ Bad <;> simp [hx] <;> positivity
    calc
      _ ≤ ∑ x : (Fin n × Fin n) × (Fin n × Fin n),
            ((if x ∈ Bad then (1 : ℝ) else 0) + 8 / (n : ℝ)) := Finset.sum_le_sum (fun x _ => h1 x)
      _ = (Bad.card : ℝ) + ((n : ℝ) ^ 4) * (8 / (n : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
            Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ 6 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 3 := by
          have hBr : (Bad.card : ℝ) ≤ 6 * (n : ℝ) ^ 3 := by exact_mod_cast hBad_card
          have h4 : (n : ℝ) ^ 4 * (8 / (n : ℝ)) = 8 * (n : ℝ) ^ 3 := by
            field_simp [ne_of_gt hn_pos]
          linarith
      _ ≤ 20 * (n : ℝ) ^ 3 := by nlinarith [pow_pos hn_pos 3]
  exact le_trans hsum_all hrhs

lemma perm_hits_VarS {n : Nat} (hn100 : 100 ≤ n) (P : Finset (Fin n × Fin n)) :
    (∑ σ : Equiv.Perm (Fin n), (permS P σ - 4 * (n : ℝ) * permVar P) ^ 2) / (n.factorial : ℝ) ≤
      2000 * (n : ℝ) ^ 3 := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  let X := permX P
  let μ := permMu P
  let vX := permVar P
  let S := permS P
  let Lin := permLin P
  let T1 := permT1 P
  set mLin := (∑ τ : Equiv.Perm (Fin n), Lin τ) / (n.factorial : ℝ)
  set mX2 := (∑ τ : Equiv.Perm (Fin n), X τ ^ 2) / (n.factorial : ℝ)
  set mT1 := (∑ τ : Equiv.Perm (Fin n), T1 τ) / (n.factorial : ℝ)
  have hS_decomp : ∀ σ : Equiv.Perm (Fin n), S σ = 2 * (n : ℝ) * μ + Lin σ + 2 * X σ ^ 2 + 2 * T1 σ :=
    perm_hits_S_decomp (by omega : 2 ≤ n) P
  have hES : (∑ σ : Equiv.Perm (Fin n), S σ) / (n.factorial : ℝ) = 4 * (n : ℝ) * vX :=
    (perm_hits_EX4_ES hn100 P).2
  have hVLin : (∑ σ : Equiv.Perm (Fin n), (Lin σ - mLin) ^ 2) / (n.factorial : ℝ) ≤ 100 * (n : ℝ) ^ 3 :=
    perm_hits_VLin hn100 P
  have hVX2 : (∑ σ : Equiv.Perm (Fin n), (X σ ^ 2 - mX2) ^ 2) / (n.factorial : ℝ) ≤ 20 * (n : ℝ) ^ 3 :=
    perm_hits_VX2 hn100 P
  have hVT1 : (∑ σ : Equiv.Perm (Fin n), (T1 σ - mT1) ^ 2) / (n.factorial : ℝ) ≤ 20 * (n : ℝ) ^ 3 :=
    perm_hits_VT1 hn100 P
  change (∑ σ : Equiv.Perm (Fin n), (S σ - 4 * (n : ℝ) * vX) ^ 2) / (n.factorial : ℝ) ≤ 2000 * (n : ℝ) ^ 3
  have hmS : 4 * (n : ℝ) * vX = 2 * (n : ℝ) * μ + mLin + 2 * mX2 + 2 * mT1 := by
    rw [← hES]
    simp_rw [hS_decomp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    simp only [mLin, mX2, mT1]
    field_simp [ne_of_gt hfac_pos]
  have htri : ∀ σ : Equiv.Perm (Fin n),
      (S σ - 4 * (n : ℝ) * vX) ^ 2 ≤
        3 * (Lin σ - mLin) ^ 2 + 12 * (X σ ^ 2 - mX2) ^ 2 + 12 * (T1 σ - mT1) ^ 2 := by
    intro σ
    have hdiff : S σ - 4 * (n : ℝ) * vX =
        (Lin σ - mLin) + 2 * (X σ ^ 2 - mX2) + 2 * (T1 σ - mT1) := by
      rw [hS_decomp σ, hmS]; ring
    rw [hdiff]
    set a := Lin σ - mLin
    set b := 2 * (X σ ^ 2 - mX2)
    set c := 2 * (T1 σ - mT1)
    have : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    simp only [a, b, c] at this
    linarith
  have hsum_tri := div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun σ (_ : σ ∈ Finset.univ) => htri σ)) (le_of_lt hfac_pos)
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc] at hsum_tri
  have hn3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
  linarith only [hsum_tri, hVLin, hVX2, hVT1, hn3]

lemma hasDerivAt_cos_mul_const (c u : ℝ) :
    HasDerivAt (fun x : ℝ => Real.cos (x * c)) (- c * Real.sin (u * c)) u := by
  have hlin' : HasDerivAt (fun x : ℝ => x * c) (1 * c) u := (hasDerivAt_id u).mul_const c
  have hcomp := (Real.hasDerivAt_cos (u * c)).comp u hlin'
  rw [show - c * Real.sin (u * c) = - Real.sin (u * c) * (1 * c) by ring]
  exact hcomp

lemma hasDerivAt_finset_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f f' : ι → ℝ → ℝ) (u : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i u) u) :
    HasDerivAt (fun x => s.sum (fun i => f i x)) (s.sum (fun i => f' i u)) u := by
  induction s using Finset.induction with
  | empty => simpa using hasDerivAt_const u (0 : ℝ)
  | insert a s ha ih =>
    have hfun : (fun x => (insert a s).sum (fun i => f i x)) =
        (fun x => f a x + s.sum (fun i => f i x)) := by
      funext x; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma ode_to_char_err (φ φ' : ℝ → ℝ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h0 : φ 0 = 1) (heven : ∀ u : ℝ, φ (- u) = φ u)
    (hderiv : ∀ u : ℝ, HasDerivAt φ (φ' u) u)
    (hode : ∀ u : ℝ, |φ' u + u * φ u| ≤ A * u ^ 2 + B * |u|) :
    ∀ u : ℝ, |φ u - Real.exp (- u ^ 2 / 2)| ≤ (A + B) * (|u| ^ 3 + |u| ^ 2) := by
  have hpos_case : ∀ u : ℝ, 0 ≤ u → |φ u - Real.exp (- u ^ 2 / 2)| ≤ (A + B) * (u ^ 3 + u ^ 2) := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hupos
    · simp [h0]
    · let F : ℝ → ℝ := fun x => Real.exp (x ^ 2 / 2) * φ x
      let F' : ℝ → ℝ := fun x => Real.exp (x ^ 2 / 2) * (φ' x + x * φ x)
      have hF_deriv : ∀ x : ℝ, HasDerivAt F (F' x) x := by
        intro x
        have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
          have hsq := hasDerivAt_pow 2 x
          have hd := hsq.div_const 2
          rw [show ((2 : Nat) : ℝ) * x ^ (2 - 1) / 2 = x by norm_num] at hd
          exact hd
        have h2 : HasDerivAt (fun t : ℝ => Real.exp (t ^ 2 / 2)) (Real.exp (x ^ 2 / 2) * x) x := by
          exact (Real.hasDerivAt_exp (x ^ 2 / 2)).comp x h1
        have h3 := h2.mul (hderiv x)
        rw [show Real.exp (x ^ 2 / 2) * x * φ x + Real.exp (x ^ 2 / 2) * φ' x = F' x by simp only [F']; ring] at h3
        exact h3
      have hF_cont : ContinuousOn F (Set.Icc 0 u) :=
        fun x _ => (hF_deriv x).continuousAt.continuousWithinAt
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope F F' hupos hF_cont
        (fun x _ => hF_deriv x)
      have hF0 : F 0 = 1 := by simp [F, h0]
      have hFu : F u - 1 = u * F' c := by
        rw [← hF0, hc_eq, sub_zero]
        field_simp [ne_of_gt hupos]
      have hc_pos : 0 < c := hc_mem.1
      have hc_lt : c < u := hc_mem.2
      have hexp_le : Real.exp (c ^ 2 / 2) ≤ Real.exp (u ^ 2 / 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [hc_pos, hc_lt]
      have hFc_bd : |F' c| ≤ Real.exp (u ^ 2 / 2) * ((A + B) * (u ^ 2 + u)) := by
        simp only [F', abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 := hode c
        rw [abs_of_pos hc_pos] at h1
        have hc2 : c ^ 2 ≤ u ^ 2 := by nlinarith only [hc_pos, hc_lt]
        have h2 : A * c ^ 2 + B * c ≤ (A + B) * (u ^ 2 + u) := by
          nlinarith only [hA, hB, hc2, hc_pos, hc_lt]
        exact mul_le_mul hexp_le (le_trans h1 h2) (abs_nonneg _) (le_of_lt (Real.exp_pos _))
      have hdiff : φ u - Real.exp (- u ^ 2 / 2) = (F u - 1) / Real.exp (u ^ 2 / 2) := by
        simp only [F]
        have heq : Real.exp (- u ^ 2 / 2) = 1 / Real.exp (u ^ 2 / 2) := by
          rw [neg_div, Real.exp_neg, one_div]
        rw [heq]
        field_simp [ne_of_gt (Real.exp_pos (u ^ 2 / 2))]
      rw [hdiff, abs_div, abs_of_pos (Real.exp_pos _), hFu, abs_mul, abs_of_pos hupos]
      rw [div_le_iff₀ (Real.exp_pos _)]
      calc
        u * |F' c| ≤ u * (Real.exp (u ^ 2 / 2) * ((A + B) * (u ^ 2 + u))) :=
          mul_le_mul_of_nonneg_left hFc_bd (le_of_lt hupos)
        _ = (A + B) * (u ^ 3 + u ^ 2) * Real.exp (u ^ 2 / 2) := by ring
  intro u
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu]
    exact hpos_case u hu
  · have hneg : 0 ≤ - u := by linarith
    have h1 := hpos_case (- u) hneg
    rw [abs_of_neg (lt_of_not_ge hu)]
    have hlhs : φ (- u) - Real.exp (- (- u) ^ 2 / 2) = φ u - Real.exp (- u ^ 2 / 2) := by
      rw [heven u, neg_sq]
    rw [hlhs] at h1
    exact h1

lemma perm_hits_EabsD {n : Nat} (hn100 : 100 ≤ n) (P : Finset (Fin n × Fin n))
    (hvar_gt : (n : ℝ) / 100 < permVar P) :
    (∑ σ : Equiv.Perm (Fin n), |permS P σ / (4 * (n : ℝ) * permVar P) - 1|) / (n.factorial : ℝ) ≤
      1200 / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  let vX := permVar P
  let S := permS P
  have hVarS : (∑ σ : Equiv.Perm (Fin n), (S σ - 4 * (n : ℝ) * vX) ^ 2) / (n.factorial : ℝ) ≤
      2000 * (n : ℝ) ^ 3 := perm_hits_VarS hn100 P
  let D : Equiv.Perm (Fin n) → ℝ := fun σ => S σ / (4 * (n : ℝ) * vX)
  change (∑ σ : Equiv.Perm (Fin n), |D σ - 1|) / (n.factorial : ℝ) ≤ 1200 / Real.sqrt (n : ℝ)
  have hcs : ((∑ σ : Equiv.Perm (Fin n), |D σ - 1|) / (n.factorial : ℝ)) ^ 2 ≤
      (∑ σ : Equiv.Perm (Fin n), (D σ - 1) ^ 2) / (n.factorial : ℝ) := by
    have h1 : (∑ σ : Equiv.Perm (Fin n), |D σ - 1|) ^ 2 ≤
        (n.factorial : ℝ) * ∑ σ : Equiv.Perm (Fin n), (D σ - 1) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Equiv.Perm (Fin n)))
        (fun _ => (1 : ℝ)) (fun σ => |D σ - 1|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs] at h
      exact h
    rw [div_pow]
    have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (n.factorial : ℝ) ^ 2)
    have hr : (n.factorial : ℝ) * (∑ σ : Equiv.Perm (Fin n), (D σ - 1) ^ 2) /
        (n.factorial : ℝ) ^ 2 =
        (∑ σ : Equiv.Perm (Fin n), (D σ - 1) ^ 2) / (n.factorial : ℝ) := by
      field_simp [ne_of_gt hfac_pos]
    linarith
  have hVarD : (∑ σ : Equiv.Perm (Fin n), (D σ - 1) ^ 2) / (n.factorial : ℝ) ≤
      1440000 / (n : ℝ) := by
    have hvX_pos : 0 < vX := by linarith
    have hden_pos : 0 < 4 * (n : ℝ) * vX := by positivity
    have hrew : ∀ σ, (D σ - 1) ^ 2 = (S σ - 4 * (n : ℝ) * vX) ^ 2 / (4 * (n : ℝ) * vX) ^ 2 := by
      intro σ; simp only [D]; field_simp [ne_of_gt hden_pos]
    simp_rw [hrew, ← sum_div_eq]
    rw [div_right_comm]
    have hden_lb : (n : ℝ) ^ 4 / 625 ≤ (4 * (n : ℝ) * vX) ^ 2 := by
      have h1 : (n : ℝ) ^ 2 / 25 < 4 * (n : ℝ) * vX := by nlinarith
      nlinarith
    calc
      ((∑ σ : Equiv.Perm (Fin n), (S σ - 4 * (n : ℝ) * vX) ^ 2) / (n.factorial : ℝ)) /
          (4 * (n : ℝ) * vX) ^ 2
        ≤ (2000 * (n : ℝ) ^ 3) / ((n : ℝ) ^ 4 / 625) := by
          apply div_le_div₀ (by positivity) hVarS (by positivity) hden_lb
      _ = 1250000 / (n : ℝ) := by field_simp [ne_of_gt hn_pos]; ring
      _ ≤ 1440000 / (n : ℝ) := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hn_pos)
  have hnn : 0 ≤ (∑ σ : Equiv.Perm (Fin n), |D σ - 1|) / (n.factorial : ℝ) :=
    div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (le_of_lt hfac_pos)
  rw [← Real.sqrt_sq hnn]
  calc
    Real.sqrt (((∑ σ : Equiv.Perm (Fin n), |D σ - 1|) / (n.factorial : ℝ)) ^ 2)
      ≤ Real.sqrt (1440000 / (n : ℝ)) := Real.sqrt_le_sqrt (le_trans hcs hVarD)
    _ = 1200 / Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_div (by norm_num)]
        have : Real.sqrt 1440000 = 1200 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1200)]; norm_num
        rw [this]

lemma perm_hits_stein_ident {n : Nat} (hn100 : 100 ≤ n) (P : Finset (Fin n × Fin n))
    (hvar_gt : (n : ℝ) / 100 < permVar P) (u : ℝ) :
    let sX : ℝ := Real.sqrt (permVar P)
    let W : Equiv.Perm (Fin n) → ℝ := fun σ => (permX P σ - permMu P) / sX
    let D : Equiv.Perm (Fin n) → ℝ := fun σ => permS P σ / (4 * (n : ℝ) * permVar P)
    (- ((∑ σ : Equiv.Perm (Fin n), - W σ * Real.sin (u * W σ)) / (n.factorial : ℝ)) =
      (1 / (4 * (n : ℝ) * sX)) *
        ∑ I : Fin n, ∑ J : Fin n, ∑ σ : Equiv.Perm (Fin n),
          permDelta P σ I J * (Real.sin (u * W (σ * Equiv.swap I J)) - Real.sin (u * W σ)) / (n.factorial : ℝ)) ∧
    (u * ((∑ σ : Equiv.Perm (Fin n), D σ * Real.cos (u * W σ)) / (n.factorial : ℝ)) =
      (1 / (4 * (n : ℝ) * sX)) *
        ∑ I : Fin n, ∑ J : Fin n, ∑ σ : Equiv.Perm (Fin n),
          permDelta P σ I J * (u * (W (σ * Equiv.swap I J) - W σ) * Real.cos (u * W σ)) / (n.factorial : ℝ)) := by
  intro sX W D
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  let X := permX P
  let μ := permMu P
  let vX := permVar P
  let Δ := permDelta P
  let S := permS P
  have hvX_nn : 0 ≤ vX := div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (le_of_lt hfac_pos)
  have hsX_pos : 0 < sX := Real.sqrt_pos.mpr (by linarith)
  have hsX_sq : sX ^ 2 = vX := Real.sq_sqrt hvX_nn
  obtain ⟨hswap_diff0, _, hlin0, hexch⟩ := perm_hits_basic (by omega) P
  have hswap_diff : ∀ (σ : Equiv.Perm (Fin n)) (I J : Fin n), X (σ * Equiv.swap I J) - X σ = Δ σ I J := hswap_diff0
  have hlin : ∀ σ : Equiv.Perm (Fin n), ∑ I : Fin n, ∑ J : Fin n, Δ σ I J = - 2 * (n : ℝ) * (X σ - μ) := hlin0
  constructor
  · have hlhs : (- 2 * (n : ℝ) * sX) * (∑ σ : Equiv.Perm (Fin n), W σ * Real.sin (u * W σ)) =
        ∑ I : Fin n, ∑ J : Fin n, ∑ σ : Equiv.Perm (Fin n), Δ σ I J * Real.sin (u * W σ) := by
      rw [Finset.mul_sum]
      have h1 : ∀ σ : Equiv.Perm (Fin n),
          (- 2 * (n : ℝ) * sX) * (W σ * Real.sin (u * W σ)) =
            (∑ I : Fin n, ∑ J : Fin n, Δ σ I J) * Real.sin (u * W σ) := by
        intro σ
        rw [hlin σ]
        have hWσ : W σ = (X σ - μ) / sX := rfl
        rw [hWσ]
        field_simp [ne_of_gt hsX_pos]
      rw [Finset.sum_congr rfl (fun σ _ => h1 σ)]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro I _
      rw [Finset.sum_comm]
    have hsym : ∀ I J : Fin n,
        ∑ σ : Equiv.Perm (Fin n), Δ σ I J * (Real.sin (u * W (σ * Equiv.swap I J)) - Real.sin (u * W σ)) =
        - 2 * ∑ σ : Equiv.Perm (Fin n), Δ σ I J * Real.sin (u * W σ) := by
      intro I J
      have h1 : ∀ σ, Δ σ I J * (Real.sin (u * W (σ * Equiv.swap I J)) - Real.sin (u * W σ)) =
          Δ σ I J * Real.sin (u * W (σ * Equiv.swap I J)) - Δ σ I J * Real.sin (u * W σ) :=
        fun σ => by ring
      rw [Finset.sum_congr rfl (fun σ _ => h1 σ), Finset.sum_sub_distrib]
      have he := hexch (fun σ1 σ2 => (X σ2 - X σ1) * Real.sin (u * W σ1)) I J
      simp_rw [hswap_diff] at he
      have hneg : ∑ σ : Equiv.Perm (Fin n), Δ σ I J * Real.sin (u * W (σ * Equiv.swap I J)) =
          - ∑ σ : Equiv.Perm (Fin n), Δ σ I J * Real.sin (u * W σ) := by
        rw [he, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro σ _
        have hanti : X σ - X (σ * Equiv.swap I J) = - Δ σ I J := by linarith [hswap_diff σ I J]
        rw [hanti]; ring
      linarith
    have h2 : ∑ I : Fin n, ∑ J : Fin n, ∑ σ : Equiv.Perm (Fin n),
        permDelta P σ I J * (Real.sin (u * W (σ * Equiv.swap I J)) - Real.sin (u * W σ)) =
        4 * (n : ℝ) * sX * ∑ σ : Equiv.Perm (Fin n), W σ * Real.sin (u * W σ) := by
      change ∑ I : Fin n, ∑ J : Fin n, ∑ σ : Equiv.Perm (Fin n),
          Δ σ I J * (Real.sin (u * W (σ * Equiv.swap I J)) - Real.sin (u * W σ)) = _
      rw [Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun J _ => hsym I J))]
      simp_rw [← Finset.mul_sum]
      rw [← hlhs]; ring
    simp_rw [← sum_div_eq]
    rw [h2]
    simp only [neg_mul, Finset.sum_neg_distrib, neg_div, neg_neg]
    set Tsin : ℝ := ∑ σ : Equiv.Perm (Fin n), W σ * Real.sin (u * W σ)
    field_simp [ne_of_gt hn_pos, ne_of_gt hsX_pos, ne_of_gt hfac_pos]
  · simp_rw [← sum_div_eq]
    have h1 : ∑ I : Fin n, ∑ J : Fin n, ∑ σ : Equiv.Perm (Fin n),
        permDelta P σ I J * (u * (W (σ * Equiv.swap I J) - W σ) * Real.cos (u * W σ)) =
        (u / sX) * ∑ σ : Equiv.Perm (Fin n), S σ * Real.cos (u * W σ) := by
      change ∑ I : Fin n, ∑ J : Fin n, ∑ σ : Equiv.Perm (Fin n),
          Δ σ I J * (u * (W (σ * Equiv.swap I J) - W σ) * Real.cos (u * W σ)) = _
      have hin : ∀ I J σ,
          Δ σ I J * (u * (W (σ * Equiv.swap I J) - W σ) * Real.cos (u * W σ)) =
          (u / sX) * (Δ σ I J ^ 2 * Real.cos (u * W σ)) := by
        intro I J σ
        have hW : W (σ * Equiv.swap I J) - W σ = Δ σ I J / sX := by
          simp only [W]; rw [← sub_div]; congr 1; linarith [hswap_diff σ I J]
        rw [hW]; ring
      rw [Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun J _ =>
        Finset.sum_congr rfl (fun σ _ => hin I J σ)))]
      simp_rw [← Finset.mul_sum]
      congr 1
      have hswap1 : ∀ I : Fin n, ∑ J : Fin n, ∑ σ : Equiv.Perm (Fin n), Δ σ I J ^ 2 * Real.cos (u * W σ) =
          ∑ σ : Equiv.Perm (Fin n), ∑ J : Fin n, Δ σ I J ^ 2 * Real.cos (u * W σ) := fun _ => Finset.sum_comm
      rw [Finset.sum_congr rfl (fun I _ => hswap1 I), Finset.sum_comm]
      apply Finset.sum_congr rfl; intro σ _
      change ∑ I : Fin n, ∑ J : Fin n, Δ σ I J ^ 2 * Real.cos (u * W σ) =
        (∑ I : Fin n, ∑ J : Fin n, Δ σ I J ^ 2) * Real.cos (u * W σ)
      simp only [Finset.sum_mul]
    rw [h1]
    have hD : ∑ σ : Equiv.Perm (Fin n), D σ * Real.cos (u * W σ) =
        (∑ σ : Equiv.Perm (Fin n), S σ * Real.cos (u * W σ)) / (4 * (n : ℝ) * vX) := by
      simp only [D, div_mul_eq_mul_div, ← sum_div_eq]; rfl
    rw [hD, ← hsX_sq]
    field_simp [ne_of_gt hn_pos, ne_of_gt hsX_pos, ne_of_gt hfac_pos]

lemma perm_hits_stein_ode {n : Nat} (hn100 : 100 ≤ n) (P : Finset (Fin n × Fin n))
    (hvar_gt : (n : ℝ) / 100 < permVar P) (u : ℝ) :
    let sX : ℝ := Real.sqrt (permVar P)
    let W : Equiv.Perm (Fin n) → ℝ := fun σ => (permX P σ - permMu P) / sX
    |(∑ σ : Equiv.Perm (Fin n), - W σ * Real.sin (u * W σ)) / (n.factorial : ℝ) +
      u * ((∑ σ : Equiv.Perm (Fin n), Real.cos (u * W σ)) / (n.factorial : ℝ))| ≤
      (20 / Real.sqrt (n : ℝ)) * u ^ 2 + (1200 / Real.sqrt (n : ℝ)) * |u| := by
  intro sX W
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hvX_nn : 0 ≤ permVar P := div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (le_of_lt hfac_pos)
  have hsX_pos : 0 < sX := Real.sqrt_pos.mpr (by linarith)
  have hsX_sq : sX ^ 2 = permVar P := Real.sq_sqrt hvX_nn
  have hsX_lb : Real.sqrt (n : ℝ) / 10 < sX := by
    have h1 : (Real.sqrt (n : ℝ) / 10) ^ 2 = (n : ℝ) / 100 := by
      rw [div_pow, Real.sq_sqrt (le_of_lt hn_pos)]; norm_num
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt (n : ℝ) / 10), h1]
    exact Real.sqrt_lt_sqrt (by positivity) hvar_gt
  obtain ⟨hswap_diff, hΔ_abs, _, _⟩ := perm_hits_basic (by omega) P
  have hES : (∑ σ : Equiv.Perm (Fin n), permS P σ) / (n.factorial : ℝ) = 4 * (n : ℝ) * permVar P :=
    (perm_hits_EX4_ES hn100 P).2
  let D : Equiv.Perm (Fin n) → ℝ := fun σ => permS P σ / (4 * (n : ℝ) * permVar P)
  have hEabsD : (∑ σ : Equiv.Perm (Fin n), |D σ - 1|) / (n.factorial : ℝ) ≤ 1200 / Real.sqrt (n : ℝ) :=
    perm_hits_EabsD hn100 P hvar_gt
  obtain ⟨hstep1, hmain⟩ := perm_hits_stein_ident hn100 P hvar_gt u
  have herr1 : |- ((∑ σ : Equiv.Perm (Fin n), - W σ * Real.sin (u * W σ)) / (n.factorial : ℝ)) -
      u * ((∑ σ : Equiv.Perm (Fin n), D σ * Real.cos (u * W σ)) / (n.factorial : ℝ))| ≤
      (20 / Real.sqrt (n : ℝ)) * u ^ 2 := by
    have hrew : - ((∑ σ : Equiv.Perm (Fin n), - W σ * Real.sin (u * W σ)) / (n.factorial : ℝ)) -
        u * ((∑ σ : Equiv.Perm (Fin n), D σ * Real.cos (u * W σ)) / (n.factorial : ℝ)) =
        (1 / (4 * (n : ℝ) * sX)) *
          ∑ I : Fin n, ∑ J : Fin n, ∑ σ : Equiv.Perm (Fin n),
            permDelta P σ I J * ((Real.sin (u * W (σ * Equiv.swap I J)) - Real.sin (u * W σ)) -
              u * (W (σ * Equiv.swap I J) - W σ) * Real.cos (u * W σ)) / (n.factorial : ℝ) := by
      have hs1 : - ((∑ σ : Equiv.Perm (Fin n), - W σ * Real.sin (u * W σ)) / (n.factorial : ℝ)) =
          (1 / (4 * (n : ℝ) * sX)) *
            ∑ I : Fin n, ∑ J : Fin n, ∑ σ : Equiv.Perm (Fin n),
              permDelta P σ I J * (Real.sin (u * W (σ * Equiv.swap I J)) - Real.sin (u * W σ)) / (n.factorial : ℝ) :=
        hstep1
      have hm1 : u * ((∑ σ : Equiv.Perm (Fin n), D σ * Real.cos (u * W σ)) / (n.factorial : ℝ)) =
          (1 / (4 * (n : ℝ) * sX)) *
            ∑ I : Fin n, ∑ J : Fin n, ∑ σ : Equiv.Perm (Fin n),
              permDelta P σ I J * (u * (W (σ * Equiv.swap I J) - W σ) * Real.cos (u * W σ)) / (n.factorial : ℝ) :=
        hmain
      rw [hs1, hm1, ← mul_sub]
      congr 1
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro I _
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro J _
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro σ _
      ring
    rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * (n : ℝ) * sX))]
    have hbd : |∑ I : Fin n, ∑ J : Fin n, ∑ σ : Equiv.Perm (Fin n),
          permDelta P σ I J * ((Real.sin (u * W (σ * Equiv.swap I J)) - Real.sin (u * W σ)) -
            u * (W (σ * Equiv.swap I J) - W σ) * Real.cos (u * W σ)) / (n.factorial : ℝ)| ≤
        ∑ I : Fin n, ∑ J : Fin n, ∑ σ : Equiv.Perm (Fin n),
          (2 * u ^ 2 / sX ^ 2) * (permDelta P σ I J ^ 2 / (n.factorial : ℝ)) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      apply Finset.sum_le_sum; intro I _
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      apply Finset.sum_le_sum; intro J _
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      apply Finset.sum_le_sum; intro σ _
      rw [abs_div, abs_of_pos hfac_pos, abs_mul]
      conv_rhs => rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (le_of_lt hfac_pos)
      have ht := sin_taylor_bound (W σ) (W (σ * Equiv.swap I J)) u
      have hW : W (σ * Equiv.swap I J) - W σ = permDelta P σ I J / sX := by
        simp only [W]; rw [← sub_div]; congr 1; linarith [hswap_diff σ I J]
      have hWsq : (W (σ * Equiv.swap I J) - W σ) ^ 2 = permDelta P σ I J ^ 2 / sX ^ 2 := by
        rw [hW, div_pow]
      rw [hWsq] at ht
      have hΔ2 := hΔ_abs σ I J
      have hmul : |permDelta P σ I J| * |Real.sin (u * W (σ * Equiv.swap I J)) - Real.sin (u * W σ) -
          u * (W (σ * Equiv.swap I J) - W σ) * Real.cos (u * W σ)| ≤
          2 * (u ^ 2 * (permDelta P σ I J ^ 2 / sX ^ 2)) :=
        mul_le_mul hΔ2 ht (abs_nonneg _) (by norm_num)
      have hr : 2 * (u ^ 2 * (permDelta P σ I J ^ 2 / sX ^ 2)) =
          (2 * u ^ 2 / sX ^ 2) * permDelta P σ I J ^ 2 := by ring
      linarith only [hmul, hr]
    have hsumS : ∑ I : Fin n, ∑ J : Fin n, ∑ σ : Equiv.Perm (Fin n),
          (2 * u ^ 2 / sX ^ 2) * (permDelta P σ I J ^ 2 / (n.factorial : ℝ)) =
        (2 * u ^ 2 / sX ^ 2) * (4 * (n : ℝ) * permVar P) := by
      simp_rw [← Finset.mul_sum]
      congr 1
      rw [← hES, sum_div_eq]
      have hswap1 : ∀ I : Fin n, ∑ J : Fin n, ∑ σ : Equiv.Perm (Fin n), permDelta P σ I J ^ 2 / (n.factorial : ℝ) =
          ∑ σ : Equiv.Perm (Fin n), ∑ J : Fin n, permDelta P σ I J ^ 2 / (n.factorial : ℝ) := fun _ => Finset.sum_comm
      rw [Finset.sum_congr rfl (fun I _ => hswap1 I), Finset.sum_comm]
      apply Finset.sum_congr rfl; intro σ _
      change ∑ I : Fin n, ∑ J : Fin n, permDelta P σ I J ^ 2 / (n.factorial : ℝ) =
        (∑ I : Fin n, ∑ J : Fin n, permDelta P σ I J ^ 2) / (n.factorial : ℝ)
      simp_rw [sum_div_eq]
    refine le_trans (mul_le_mul_of_nonneg_left hbd (by positivity)) ?_
    rw [hsumS]
    have heq1 : 1 / (4 * (n : ℝ) * sX) * ((2 * u ^ 2 / sX ^ 2) * (4 * (n : ℝ) * permVar P)) = 2 * u ^ 2 / sX := by
      rw [← hsX_sq]; field_simp [ne_of_gt hn_pos, ne_of_gt hsX_pos]
    rw [heq1]
    have h1 : 2 / sX ≤ 20 / Real.sqrt (n : ℝ) := by
      rw [div_le_div_iff₀ hsX_pos (by positivity)]
      linarith only [hsX_lb]
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg u)
    have hr : 2 * u ^ 2 / sX = 2 / sX * u ^ 2 := by ring
    linarith only [h2, hr]
  have herr2 : |u * ((∑ σ : Equiv.Perm (Fin n), D σ * Real.cos (u * W σ)) / (n.factorial : ℝ)) -
      u * ((∑ σ : Equiv.Perm (Fin n), Real.cos (u * W σ)) / (n.factorial : ℝ))| ≤
      (1200 / Real.sqrt (n : ℝ)) * |u| := by
    rw [← mul_sub, abs_mul, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg u)
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hfac_pos]
    have h1 : |∑ σ : Equiv.Perm (Fin n), (D σ * Real.cos (u * W σ) - Real.cos (u * W σ))| ≤
        ∑ σ : Equiv.Perm (Fin n), |D σ - 1| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      apply Finset.sum_le_sum; intro σ _
      have : D σ * Real.cos (u * W σ) - Real.cos (u * W σ) = (D σ - 1) * Real.cos (u * W σ) := by ring
      rw [this, abs_mul]
      calc
        |D σ - 1| * |Real.cos (u * W σ)| ≤ |D σ - 1| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
        _ = |D σ - 1| := mul_one _
    exact le_trans (div_le_div_of_nonneg_right h1 (le_of_lt hfac_pos)) hEabsD
  have htri : |(∑ σ : Equiv.Perm (Fin n), - W σ * Real.sin (u * W σ)) / (n.factorial : ℝ) +
      u * ((∑ σ : Equiv.Perm (Fin n), Real.cos (u * W σ)) / (n.factorial : ℝ))| =
      |(- ((∑ σ : Equiv.Perm (Fin n), - W σ * Real.sin (u * W σ)) / (n.factorial : ℝ)) -
        u * ((∑ σ : Equiv.Perm (Fin n), D σ * Real.cos (u * W σ)) / (n.factorial : ℝ))) +
        (u * ((∑ σ : Equiv.Perm (Fin n), D σ * Real.cos (u * W σ)) / (n.factorial : ℝ)) -
        u * ((∑ σ : Equiv.Perm (Fin n), Real.cos (u * W σ)) / (n.factorial : ℝ)))| := by
    rw [← abs_neg]
    congr 1; ring
  rw [htri]
  exact le_trans (abs_add_le _ _) (add_le_add herr1 herr2)

lemma perm_hits_char_err {n : Nat} (hn100 : 100 ≤ n) (P : Finset (Fin n × Fin n))
    (hvar_gt : (n : ℝ) / 100 < permVar P) :
    let sX : ℝ := Real.sqrt (permVar P)
    let W : Equiv.Perm (Fin n) → ℝ := fun σ => (permX P σ - permMu P) / sX
    ∀ u : ℝ, |(∑ σ : Equiv.Perm (Fin n), Real.cos (u * W σ)) / (n.factorial : ℝ) - Real.exp (- u ^ 2 / 2)| ≤
      (1220 / Real.sqrt (n : ℝ)) * (|u| ^ 3 + |u| ^ 2) := by
  intro sX W
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  let φ : ℝ → ℝ := fun u => (∑ σ : Equiv.Perm (Fin n), Real.cos (u * W σ)) / (n.factorial : ℝ)
  let φ' : ℝ → ℝ := fun u => (∑ σ : Equiv.Perm (Fin n), - W σ * Real.sin (u * W σ)) / (n.factorial : ℝ)
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (φ' u) u := by
    intro u
    have hsum : HasDerivAt (fun x => ∑ σ : Equiv.Perm (Fin n), Real.cos (x * W σ))
        (∑ σ : Equiv.Perm (Fin n), - W σ * Real.sin (u * W σ)) u :=
      hasDerivAt_finset_sum' Finset.univ (fun σ x => Real.cos (x * W σ))
        (fun σ x => - W σ * Real.sin (x * W σ)) u (fun σ _ => hasDerivAt_cos_mul_const (W σ) u)
    simpa only [φ, φ'] using hsum.div_const (n.factorial : ℝ)
  have hφ0 : φ 0 = 1 := by
    simp only [φ, zero_mul, Real.cos_zero, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, mul_one, div_self (ne_of_gt hfac_pos)]
  have hφ_even : ∀ u : ℝ, φ (- u) = φ u := by
    intro u
    exact congrArg (fun x => x / (n.factorial : ℝ))
      (Finset.sum_congr rfl (fun σ _ => by rw [neg_mul, Real.cos_neg]))
  have hAB : 20 / Real.sqrt (n : ℝ) + 1200 / Real.sqrt (n : ℝ) = 1220 / Real.sqrt (n : ℝ) := by ring
  have hres := ode_to_char_err φ φ' (20 / Real.sqrt (n : ℝ)) (1200 / Real.sqrt (n : ℝ))
    (by positivity) (by positivity) hφ0 hφ_even hφ_deriv (fun u => perm_hits_stein_ode hn100 P hvar_gt u)
  rw [hAB] at hres
  exact hres

lemma perm_hits_Eexp_lb {n : Nat} (hn : 1 ≤ n) (W : Equiv.Perm (Fin n) → ℝ) (lam : ℝ) (hlam_pos : 0 < lam)
    (hφ_err : ∀ u : ℝ, |(∑ σ : Equiv.Perm (Fin n), Real.cos (u * W σ)) / (n.factorial : ℝ) - Real.exp (- u ^ 2 / 2)| ≤
      (1220 / Real.sqrt (n : ℝ)) * (|u| ^ 3 + |u| ^ 2)) :
    1 / Real.sqrt (1 + lam) - (4000 * (1 + 4 * lam + 64 * lam ^ 2) * Real.sqrt 2) / Real.sqrt (n : ℝ) ≤
      (∑ σ : Equiv.Perm (Fin n), Real.exp (- lam * W σ ^ 2 / 2)) / (n.factorial : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  let φ : ℝ → ℝ := fun u => (∑ σ : Equiv.Perm (Fin n), Real.cos (u * W σ)) / (n.factorial : ℝ)
  set Cstein : ℝ := 4000 * (1 + 4 * lam + 64 * lam ^ 2) * Real.sqrt 2
  have hint_term : ∀ σ : Equiv.Perm (Fin n),
      MeasureTheory.Integrable (fun u : ℝ => Real.cos (W σ * u) * Real.exp (- u ^ 2 / (2 * lam)))
        MeasureTheory.volume := by
    intro σ
    have hdom := integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * lam))
    refine hdom.mono' ?_ ?_
    · exact ((Real.continuous_cos.comp (by fun_prop)).mul
        (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
    · filter_upwards with u
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have heq : - u ^ 2 / (2 * lam) = -(1 / (2 * lam)) * u ^ 2 := by ring
      rw [heq]
      calc
        |Real.cos (W σ * u)| * Real.exp (-(1 / (2 * lam)) * u ^ 2)
          ≤ 1 * Real.exp (-(1 / (2 * lam)) * u ^ 2) :=
            mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-(1 / (2 * lam)) * u ^ 2) := one_mul _
  have hint_φ : MeasureTheory.Integrable (fun u : ℝ => φ u * Real.exp (- u ^ 2 / (2 * lam)))
      MeasureTheory.volume := by
    have hdom := integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * lam))
    refine hdom.mono' ?_ ?_
    · have hcφ : Continuous φ := by
        apply Continuous.div_const
        refine Finset.induction_on (Finset.univ : Finset (Equiv.Perm (Fin n))) ?_ ?_
        · simp [continuous_const]
        · intro a s ha ih
          have heq : (fun u : ℝ => (insert a s).sum (fun σ => Real.cos (u * W σ))) =
              (fun u : ℝ => Real.cos (u * W a) + s.sum (fun σ => Real.cos (u * W σ))) := by
            funext u; exact Finset.sum_insert ha
          rw [heq]
          exact (Real.continuous_cos.comp (continuous_id.mul continuous_const)).add ih
      exact (hcφ.mul (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
    · filter_upwards with u
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hφ1 : |φ u| ≤ 1 := by
        simp only [φ, abs_div, abs_of_pos hfac_pos]
        rw [div_le_one hfac_pos]
        calc
          |∑ σ : Equiv.Perm (Fin n), Real.cos (u * W σ)|
            ≤ ∑ σ : Equiv.Perm (Fin n), |Real.cos (u * W σ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _σ : Equiv.Perm (Fin n), (1 : ℝ) := Finset.sum_le_sum (fun σ _ => Real.abs_cos_le_one _)
          _ = (n.factorial : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have heq : - u ^ 2 / (2 * lam) = -(1 / (2 * lam)) * u ^ 2 := by ring
      rw [heq]
      calc
        |φ u| * Real.exp (-(1 / (2 * lam)) * u ^ 2) ≤ 1 * Real.exp (-(1 / (2 * lam)) * u ^ 2) :=
          mul_le_mul_of_nonneg_right hφ1 (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-(1 / (2 * lam)) * u ^ 2) := one_mul _
  have hparseval : Real.sqrt (2 * Real.pi * lam) *
        ((∑ σ : Equiv.Perm (Fin n), Real.exp (- lam * W σ ^ 2 / 2)) / (n.factorial : ℝ)) =
      ∫ (u : ℝ), φ u * Real.exp (- u ^ 2 / (2 * lam)) := by
    have h1 : Real.sqrt (2 * Real.pi * lam) *
        (∑ σ : Equiv.Perm (Fin n), Real.exp (- lam * W σ ^ 2 / 2)) =
        ∫ (u : ℝ), ∑ σ : Equiv.Perm (Fin n), Real.cos (W σ * u) * Real.exp (- u ^ 2 / (2 * lam)) := by
      rw [Finset.mul_sum, integral_finset_sum' Finset.univ _ (fun σ _ => hint_term σ)]
      exact Finset.sum_congr rfl (fun σ _ => (integral_cos_gaussian lam hlam_pos (W σ)).symm)
    have h2 : (fun u : ℝ => φ u * Real.exp (- u ^ 2 / (2 * lam))) =
        (fun u : ℝ => (1 / (n.factorial : ℝ)) *
          ∑ σ : Equiv.Perm (Fin n), Real.cos (W σ * u) * Real.exp (- u ^ 2 / (2 * lam))) := by
      funext u
      have hcomm : (∑ σ : Equiv.Perm (Fin n), Real.cos (u * W σ)) =
          ∑ σ : Equiv.Perm (Fin n), Real.cos (W σ * u) :=
        Finset.sum_congr rfl (fun σ _ => by rw [mul_comm u (W σ)])
      simp only [φ, hcomm]
      rw [div_mul_eq_mul_div, Finset.sum_mul, one_div_mul_eq_div]
    rw [h2, MeasureTheory.integral_const_mul, ← h1]
    ring
  have hint_g : MeasureTheory.Integrable
      (fun u : ℝ => Real.exp (- u ^ 2 / 2) * Real.exp (- u ^ 2 / (2 * lam))) MeasureTheory.volume := by
    have heq : (fun u : ℝ => Real.exp (- u ^ 2 / 2) * Real.exp (- u ^ 2 / (2 * lam))) =
        (fun u : ℝ => Real.exp (- ((1 + lam) / (2 * lam)) * u ^ 2)) := by
      funext u
      rw [← Real.exp_add]
      congr 1
      field_simp [ne_of_gt hlam_pos]; ring
    rw [heq]
    exact integrable_exp_neg_mul_sq (by positivity)
  have hgauss_int : ∫ (u : ℝ), Real.exp (- u ^ 2 / 2) * Real.exp (- u ^ 2 / (2 * lam)) =
      Real.sqrt (2 * Real.pi * lam / (1 + lam)) := by
    have heq : (fun u : ℝ => Real.exp (- u ^ 2 / 2) * Real.exp (- u ^ 2 / (2 * lam))) =
        (fun u : ℝ => Real.exp (- ((1 + lam) / (2 * lam)) * u ^ 2)) := by
      funext u
      rw [← Real.exp_add]
      congr 1
      field_simp [ne_of_gt hlam_pos]; ring
    rw [heq, integral_gaussian]
    congr 1
    have h1lam : (1 + lam : ℝ) ≠ 0 := by positivity
    field_simp [ne_of_gt hlam_pos, h1lam]
  have hdom_err : ∀ u : ℝ,
      (Real.exp (- u ^ 2 / 2) - φ u) * Real.exp (- u ^ 2 / (2 * lam)) ≤
        (1220 / Real.sqrt (n : ℝ)) * (1 + 4 * lam + 64 * lam ^ 2) *
          Real.exp (- (1 / (4 * lam)) * u ^ 2) := by
    intro u
    have h1 : Real.exp (- u ^ 2 / 2) - φ u ≤ |φ u - Real.exp (- u ^ 2 / 2)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have h2 := le_trans h1 (hφ_err u)
    have hexp_split : Real.exp (- u ^ 2 / (2 * lam)) =
        Real.exp (- (1 / (4 * lam)) * u ^ 2) * Real.exp (- (1 / (4 * lam)) * u ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpoly_exp : (|u| ^ 3 + |u| ^ 2) * Real.exp (- (1 / (4 * lam)) * u ^ 2) ≤
        1 + 4 * lam + 64 * lam ^ 2 := by
      set z : ℝ := u ^ 2 / (4 * lam)
      have hz_nn : 0 ≤ z := by positivity
      have hz_le : z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
      have hz2_le : z ^ 2 ≤ 4 * Real.exp z := by
        have hhalf : z / 2 ≤ Real.exp (z / 2) := by linarith [Real.add_one_le_exp (z / 2)]
        have hsq : (z / 2) ^ 2 ≤ Real.exp (z / 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hhalf 2
        have he2 : Real.exp (z / 2) ^ 2 = Real.exp z := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [he2] at hsq
        linarith
      have hu2 : |u| ^ 2 = 4 * lam * z := by
        rw [sq_abs]; simp only [z]; field_simp [ne_of_gt hlam_pos]
      have hu3 : |u| ^ 3 ≤ 1 + u ^ 4 := by
        by_cases hu1 : |u| ≤ 1
        · have : |u| ^ 3 ≤ 1 := by
            calc
              |u| ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hu1 3
              _ = 1 := by norm_num
          nlinarith [pow_nonneg (sq_nonneg u) 2]
        · have hgt : 1 < |u| := lt_of_not_ge hu1
          have h4 : u ^ 4 = |u| ^ 4 := by
            have : u ^ 4 = (u ^ 2) ^ 2 := by ring
            rw [this, ← sq_abs u]; ring
          rw [h4]
          have : |u| ^ 3 ≤ |u| ^ 4 := by
            calc
              |u| ^ 3 = |u| ^ 3 * 1 := (mul_one _).symm
              _ ≤ |u| ^ 3 * |u| := mul_le_mul_of_nonneg_left (le_of_lt hgt) (pow_nonneg (abs_nonneg u) 3)
              _ = |u| ^ 4 := by ring
          linarith
      have hu4 : u ^ 4 = 16 * lam ^ 2 * z ^ 2 := by
        simp only [z]; field_simp [ne_of_gt hlam_pos]; ring
      have hnum : |u| ^ 3 + |u| ^ 2 ≤ (1 + 4 * lam + 64 * lam ^ 2) * Real.exp z := by
        have he1 : 1 ≤ Real.exp z := Real.one_le_exp hz_nn
        calc
          |u| ^ 3 + |u| ^ 2 ≤ 1 + 16 * lam ^ 2 * z ^ 2 + 4 * lam * z := by linarith
          _ ≤ 1 * Real.exp z + 16 * lam ^ 2 * (4 * Real.exp z) + 4 * lam * Real.exp z := by
              have h16 : 16 * lam ^ 2 * z ^ 2 ≤ 16 * lam ^ 2 * (4 * Real.exp z) :=
                mul_le_mul_of_nonneg_left hz2_le (by positivity)
              have h4l : 4 * lam * z ≤ 4 * lam * Real.exp z :=
                mul_le_mul_of_nonneg_left hz_le (by positivity)
              linarith
          _ = (1 + 4 * lam + 64 * lam ^ 2) * Real.exp z := by ring
      have hneg_exp : Real.exp (- (1 / (4 * lam)) * u ^ 2) = (Real.exp z)⁻¹ := by
        rw [← Real.exp_neg]; congr 1; simp only [z]; ring
      rw [hneg_exp]
      have := mul_le_mul_of_nonneg_right hnum (le_of_lt (inv_pos.mpr (Real.exp_pos z)))
      rwa [mul_inv_cancel_right₀ (ne_of_gt (Real.exp_pos z))] at this
    calc
      (Real.exp (- u ^ 2 / 2) - φ u) * Real.exp (- u ^ 2 / (2 * lam))
        ≤ ((1220 / Real.sqrt (n : ℝ)) * (|u| ^ 3 + |u| ^ 2)) * Real.exp (- u ^ 2 / (2 * lam)) :=
          mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos _))
      _ = (1220 / Real.sqrt (n : ℝ)) *
            ((|u| ^ 3 + |u| ^ 2) * Real.exp (- (1 / (4 * lam)) * u ^ 2)) *
            Real.exp (- (1 / (4 * lam)) * u ^ 2) := by
          rw [hexp_split]; ring
      _ ≤ (1220 / Real.sqrt (n : ℝ)) * (1 + 4 * lam + 64 * lam ^ 2) *
            Real.exp (- (1 / (4 * lam)) * u ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
          exact mul_le_mul_of_nonneg_left hpoly_exp (by positivity)
  have hint_dom : MeasureTheory.Integrable
      (fun u : ℝ => (1220 / Real.sqrt (n : ℝ)) * (1 + 4 * lam + 64 * lam ^ 2) *
        Real.exp (- (1 / (4 * lam)) * u ^ 2)) MeasureTheory.volume :=
    (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (4 * lam))).const_mul _
  have hint_diff : ∫ (u : ℝ), (Real.exp (- u ^ 2 / 2) - φ u) * Real.exp (- u ^ 2 / (2 * lam)) ≤
      (1220 / Real.sqrt (n : ℝ)) * (1 + 4 * lam + 64 * lam ^ 2) * Real.sqrt (4 * Real.pi * lam) := by
    have hsub_int : MeasureTheory.Integrable
        (fun u : ℝ => (Real.exp (- u ^ 2 / 2) - φ u) * Real.exp (- u ^ 2 / (2 * lam)))
        MeasureTheory.volume := by
      have heq : (fun u : ℝ => (Real.exp (- u ^ 2 / 2) - φ u) * Real.exp (- u ^ 2 / (2 * lam))) =
          (fun u : ℝ => Real.exp (- u ^ 2 / 2) * Real.exp (- u ^ 2 / (2 * lam)) -
            φ u * Real.exp (- u ^ 2 / (2 * lam))) := by funext u; ring
      rw [heq]
      exact hint_g.sub hint_φ
    have hmono := MeasureTheory.integral_mono hsub_int hint_dom hdom_err
    rw [MeasureTheory.integral_const_mul, integral_gaussian] at hmono
    have h4 : Real.pi / (1 / (4 * lam)) = 4 * Real.pi * lam := by
      field_simp [ne_of_gt hlam_pos]
    rw [h4] at hmono
    exact hmono
  have hsplit_int : ∫ (u : ℝ), (Real.exp (- u ^ 2 / 2) - φ u) * Real.exp (- u ^ 2 / (2 * lam)) =
      (∫ (u : ℝ), Real.exp (- u ^ 2 / 2) * Real.exp (- u ^ 2 / (2 * lam))) -
      (∫ (u : ℝ), φ u * Real.exp (- u ^ 2 / (2 * lam))) := by
    have heq : (fun u : ℝ => (Real.exp (- u ^ 2 / 2) - φ u) * Real.exp (- u ^ 2 / (2 * lam))) =
        (fun u : ℝ => Real.exp (- u ^ 2 / 2) * Real.exp (- u ^ 2 / (2 * lam)) -
          φ u * Real.exp (- u ^ 2 / (2 * lam))) := by funext u; ring
    rw [heq]
    exact MeasureTheory.integral_sub hint_g hint_φ
  rw [hsplit_int, hgauss_int, ← hparseval] at hint_diff
  have hsq_pos : 0 < Real.sqrt (2 * Real.pi * lam) := by positivity
  have hdiv_g : Real.sqrt (2 * Real.pi * lam / (1 + lam)) / Real.sqrt (2 * Real.pi * lam) =
      1 / Real.sqrt (1 + lam) := by
    rw [Real.sqrt_div (by positivity)]
    have hne1 : Real.sqrt (1 + lam) ≠ 0 := by positivity
    field_simp [ne_of_gt hsq_pos, hne1]
  have hdiv_e : Real.sqrt (4 * Real.pi * lam) / Real.sqrt (2 * Real.pi * lam) = Real.sqrt 2 := by
    have h4 : 4 * Real.pi * lam = 2 * (2 * Real.pi * lam) := by ring
    rw [h4, Real.sqrt_mul (by norm_num)]
    field_simp [ne_of_gt hsq_pos]
  have hfinal := div_le_div_of_nonneg_right hint_diff (le_of_lt hsq_pos)
  rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hsq_pos), hdiv_g] at hfinal
  have h512 : (1220 / Real.sqrt (n : ℝ)) * (1 + 4 * lam + 64 * lam ^ 2) * Real.sqrt (4 * Real.pi * lam) /
      Real.sqrt (2 * Real.pi * lam) ≤ Cstein / Real.sqrt (n : ℝ) := by
    rw [mul_div_assoc, hdiv_e]
    simp only [Cstein]
    have hnn : (0 : ℝ) ≤ (1 + 4 * lam + 64 * lam ^ 2) * Real.sqrt 2 / Real.sqrt (n : ℝ) := by positivity
    have hr1 : 1220 / Real.sqrt (n : ℝ) * (1 + 4 * lam + 64 * lam ^ 2) * Real.sqrt 2 =
        1220 * ((1 + 4 * lam + 64 * lam ^ 2) * Real.sqrt 2 / Real.sqrt (n : ℝ)) := by ring
    have hr2 : 4000 * (1 + 4 * lam + 64 * lam ^ 2) * Real.sqrt 2 / Real.sqrt (n : ℝ) =
        4000 * ((1 + 4 * lam + 64 * lam ^ 2) * Real.sqrt 2 / Real.sqrt (n : ℝ)) := by ring
    linarith
  linarith

lemma perm_hits_Eexp_ub {n : Nat} (hn : 1 ≤ n) (P : Finset (Fin n × Fin n)) (lam sX pmax : ℝ)
    (hlam_pos : 0 < lam) (hsX_pos : 0 < sX) (hpmax_nn : 0 ≤ pmax)
    (hpmax_int : ∀ z : ℤ,
      (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ => (((Finset.univ.filter (fun i : Fin n => (i, σ i) ∈ P)).card : ℤ)) = z ∨
          (((Finset.univ.filter (fun i : Fin n => (i, σ i) ∈ P)).card : ℤ)) = z + 1)).card : ℝ) /
        (n.factorial : ℝ) ≤ pmax) :
    let W : Equiv.Perm (Fin n) → ℝ := fun σ => (permX P σ - permMu P) / sX
    (∑ σ : Equiv.Perm (Fin n), Real.exp (- lam * W σ ^ 2 / 2)) / (n.factorial : ℝ) ≤
      pmax * (4 + (sX / 2) * Real.sqrt (2 * Real.pi / lam)) := by
  intro W
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  let A := permA P
  let hitsNat : Equiv.Perm (Fin n) → Nat := fun σ => (Finset.univ.filter (fun i : Fin n => (i, σ i) ∈ P)).card
  let X := permX P
  have hX_eq : ∀ σ : Equiv.Perm (Fin n), X σ = (hitsNat σ : ℝ) := by
    intro σ
    simp only [X, permX, permA, hitsNat]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  let μ := permMu P
  set m0 : ℤ := Int.floor μ
  have hm0_le : (m0 : ℝ) ≤ μ := Int.floor_le μ
  have hm0_gt : μ < (m0 : ℝ) + 1 := Int.lt_floor_add_one μ
  let bucket : Equiv.Perm (Fin n) → ℤ := fun σ => ((hitsNat σ : ℤ) - m0) / 2
  have hbucket_mem : ∀ σ : Equiv.Perm (Fin n),
      bucket σ ∈ Finset.Icc (- (n : ℤ) - 1) (n : ℤ) := by
    intro σ
    simp only [Finset.mem_Icc]
    have hh : hitsNat σ ≤ n := by
      have := Finset.card_le_univ (Finset.univ.filter (fun i : Fin n => (i, σ i) ∈ P))
      simpa using this
    have hμ_nn : 0 ≤ μ := by
      apply div_nonneg _ (le_of_lt hn_pos)
      exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => by by_cases h : (i, j) ∈ P <;> simp [A, permA, h]))
    have hμ_le : μ ≤ (n : ℝ) := by
      rw [div_le_iff₀ hn_pos]
      calc
        ∑ i : Fin n, ∑ j : Fin n, A i j ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => by by_cases h : (i, j) ∈ P <;> simp [A, permA, h]))
        _ = (n : ℝ) * (n : ℝ) := by simp [Finset.sum_const]
    have hm0_ge : 0 ≤ m0 := Int.floor_nonneg.mpr hμ_nn
    have hm0_le_n : m0 ≤ (n : ℤ) := by exact_mod_cast le_trans hm0_le hμ_le
    simp only [bucket]
    omega
  let pairW : ℤ → ℝ := fun k =>
    if k = 0 ∨ k = -1 ∨ k = 1 ∨ k = -2 then 1
    else if 2 ≤ k then Real.exp (- (2 * lam / sX ^ 2) * (((k - 1 : ℤ) : ℝ) ^ 2))
    else Real.exp (- (2 * lam / sX ^ 2) * (((- k - 2 : ℤ) : ℝ) ^ 2))
  have hpairW_ge : ∀ σ : Equiv.Perm (Fin n), Real.exp (- lam * W σ ^ 2 / 2) ≤ pairW (bucket σ) := by
    intro σ
    set k := bucket σ
    have hrange : m0 + 2 * k ≤ (hitsNat σ : ℤ) ∧ (hitsNat σ : ℤ) ≤ m0 + 2 * k + 1 := by
      simp only [k, bucket]; omega
    by_cases hmid : k = 0 ∨ k = -1 ∨ k = 1 ∨ k = -2
    · simp only [pairW, if_pos hmid]
      exact Real.exp_le_one_iff.mpr (by have h0 : 0 ≤ lam * W σ ^ 2 / 2 := (by positivity); linarith)
    · simp only [pairW, if_neg hmid]
      by_cases hk2 : 2 ≤ k
      · rw [if_pos hk2]
        apply Real.exp_le_exp.mpr
        have hd : 2 * ((k - 1 : ℤ) : ℝ) ≤ X σ - μ := by
          have h1 : (m0 : ℝ) + 2 * (k : ℝ) ≤ (hitsNat σ : ℝ) := by exact_mod_cast hrange.1
          rw [hX_eq σ]
          push_cast
          linarith
        have hnn : (0 : ℝ) ≤ 2 * ((k - 1 : ℤ) : ℝ) := by
          have : (1 : ℤ) ≤ k - 1 := by omega
          have hr : (1 : ℝ) ≤ ((k - 1 : ℤ) : ℝ) := by exact_mod_cast this
          linarith
        have hsq : (2 * ((k - 1 : ℤ) : ℝ)) ^ 2 ≤ (X σ - μ) ^ 2 :=
          pow_le_pow_left₀ hnn hd 2
        have hWsq : W σ ^ 2 = (X σ - μ) ^ 2 / sX ^ 2 := by simp only [W, div_pow]; rfl
        rw [hWsq]
        have hstep : (2 * lam / sX ^ 2) * ((k - 1 : ℤ) : ℝ) ^ 2 ≤ lam * ((X σ - μ) ^ 2 / sX ^ 2) / 2 := by
          have hl : (2 * lam / sX ^ 2) * ((k - 1 : ℤ) : ℝ) ^ 2 =
              (lam / (2 * sX ^ 2)) * (2 * ((k - 1 : ℤ) : ℝ)) ^ 2 := by ring
          have hr : lam * ((X σ - μ) ^ 2 / sX ^ 2) / 2 = (lam / (2 * sX ^ 2)) * (X σ - μ) ^ 2 := by ring
          rw [hl, hr]
          exact mul_le_mul_of_nonneg_left hsq (by positivity)
        linarith
      · rw [if_neg hk2]
        have hk_neg : k ≤ -3 := by omega
        apply Real.exp_le_exp.mpr
        have hd : 2 * ((- k - 2 : ℤ) : ℝ) ≤ μ - X σ := by
          have h1 : (hitsNat σ : ℝ) ≤ (m0 : ℝ) + 2 * (k : ℝ) + 1 := by exact_mod_cast hrange.2
          rw [hX_eq σ]
          push_cast
          linarith
        have hnn : (0 : ℝ) ≤ 2 * ((- k - 2 : ℤ) : ℝ) := by
          have : (1 : ℤ) ≤ - k - 2 := by omega
          have hr : (1 : ℝ) ≤ ((- k - 2 : ℤ) : ℝ) := by exact_mod_cast this
          linarith
        have hsq : (2 * ((- k - 2 : ℤ) : ℝ)) ^ 2 ≤ (X σ - μ) ^ 2 := by
          have : (X σ - μ) ^ 2 = (μ - X σ) ^ 2 := by ring
          rw [this]
          exact pow_le_pow_left₀ hnn hd 2
        have hWsq : W σ ^ 2 = (X σ - μ) ^ 2 / sX ^ 2 := by simp only [W, div_pow]; rfl
        rw [hWsq]
        have hstep : (2 * lam / sX ^ 2) * ((- k - 2 : ℤ) : ℝ) ^ 2 ≤ lam * ((X σ - μ) ^ 2 / sX ^ 2) / 2 := by
          have hl : (2 * lam / sX ^ 2) * ((- k - 2 : ℤ) : ℝ) ^ 2 =
              (lam / (2 * sX ^ 2)) * (2 * ((- k - 2 : ℤ) : ℝ)) ^ 2 := by ring
          have hr : lam * ((X σ - μ) ^ 2 / sX ^ 2) / 2 = (lam / (2 * sX ^ 2)) * (X σ - μ) ^ 2 := by ring
          rw [hl, hr]
          exact mul_le_mul_of_nonneg_left hsq (by positivity)
        linarith
  have hpair_sum : (∑ σ : Equiv.Perm (Fin n), Real.exp (- lam * W σ ^ 2 / 2)) / (n.factorial : ℝ) ≤
      pmax * (Finset.Icc (- (n : ℤ) - 1) (n : ℤ)).sum pairW := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun σ _ => hbucket_mem σ), sum_div_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hfib_le : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => bucket σ = k)).sum
        (fun σ => Real.exp (- lam * W σ ^ 2 / 2)) ≤
        (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => bucket σ = k)).card : ℝ) *
          pairW k := by
      calc
        _ ≤ ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => bucket σ = k)).sum
              (fun _ => pairW k) := by
            apply Finset.sum_le_sum
            intro σ hσ
            rw [← (Finset.mem_filter.mp hσ).2]
            exact hpairW_ge σ
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => bucket σ = k)).card : ℝ) /
        (n.factorial : ℝ) ≤ pmax := by
      have hsub : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => bucket σ = k) ⊆
          (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ => (hitsNat σ : ℤ) = m0 + 2 * k ∨ (hitsNat σ : ℤ) = m0 + 2 * k + 1) := by
        intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, bucket] at hσ ⊢
        omega
      exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
        (le_of_lt hfac_pos)) (hpmax_int (m0 + 2 * k))
    have hpW_nn : 0 ≤ pairW k := by
      simp only [pairW]
      split_ifs <;> positivity
    calc
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => bucket σ = k)).sum
          (fun σ => Real.exp (- lam * W σ ^ 2 / 2)) / (n.factorial : ℝ)
        ≤ ((((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => bucket σ = k)).card : ℝ) *
            pairW k) / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_right hfib_le (le_of_lt hfac_pos)
      _ = ((((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => bucket σ = k)).card : ℝ) /
            (n.factorial : ℝ)) * pairW k := by ring
      _ ≤ pmax * pairW k := mul_le_mul_of_nonneg_right hcard_le hpW_nn
  set a : ℝ := 2 * lam / sX ^ 2
  have ha_pos : 0 < a := by positivity
  have hsumW_le : (Finset.Icc (- (n : ℤ) - 1) (n : ℤ)).sum pairW ≤
      4 + (sX / 2) * Real.sqrt (2 * Real.pi / lam) := by
    set I := Finset.Icc (- (n : ℤ) - 1) (n : ℤ)
    set Ipos := I.filter (fun k : ℤ => 2 ≤ k)
    set Ineg := I.filter (fun k : ℤ => k ≤ -3)
    set Imid := I.filter (fun k : ℤ => k = 0 ∨ k = -1 ∨ k = 1 ∨ k = -2)
    have hpart : I.sum pairW = Imid.sum pairW + Ipos.sum pairW + Ineg.sum pairW := by
      have hd1 : Disjoint Imid Ipos := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Imid, Ipos, Finset.mem_filter] at h1 h2; omega
      have hd2 : Disjoint (Imid ∪ Ipos) Ineg := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Imid, Ipos, Ineg, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
      have hu : (Imid ∪ Ipos) ∪ Ineg = I := by
        ext k; simp only [Imid, Ipos, Ineg, Finset.mem_union, Finset.mem_filter]
        by_cases hk : k ∈ I <;> simp [hk] <;> omega
      rw [← hu, Finset.sum_union hd2, Finset.sum_union hd1]
    have hmid_le : Imid.sum pairW ≤ 4 := by
      have hsub : Imid ⊆ ({0, -1, 1, -2} : Finset ℤ) := by
        intro k hk; simp only [Imid, Finset.mem_filter] at hk
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hk.2
      have h1 : Imid.sum pairW = (Imid.card : ℝ) := by
        have hc : ∀ k ∈ Imid, pairW k = 1 := fun k hk => by
          simp only [pairW, if_pos (Finset.mem_filter.mp hk).2]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1]
      have hcard : Imid.card ≤ 4 :=
        le_trans (Finset.card_le_card hsub) (by decide)
      exact_mod_cast hcard
    have hpos_le : Ipos.sum pairW ≤ (1 / 2) * Real.sqrt (Real.pi / a) := by
      have h1 : Ipos.sum pairW ≤
          (Finset.range n).sum (fun j => Real.exp (- a * (((j + 1 : Nat) : ℝ) ^ 2))) := by
        have hinj : Ipos.sum pairW =
            (Ipos.image (fun k : ℤ => (k - 2).toNat)).sum
              (fun j => Real.exp (- a * (((j + 1 : Nat) : ℝ) ^ 2))) := by
          rw [Finset.sum_image]
          · apply Finset.sum_congr rfl
            intro k hk
            have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
            have hnot : ¬ (k = 0 ∨ k = -1 ∨ k = 1 ∨ k = -2) := by omega
            simp only [pairW, if_neg hnot, if_pos hk2, a]
            have hcast : (((k - 2).toNat + 1 : Nat) : ℝ) = ((k - 1 : ℤ) : ℝ) := by
              have hZ : (((k - 2).toNat + 1 : Nat) : ℤ) = k - 1 := by
                have := Int.toNat_of_nonneg (by omega : 0 ≤ k - 2)
                omega
              exact_mod_cast hZ
            rw [hcast]
          · intro k1 hk1 k2 hk2 heq
            simp only [Finset.mem_coe, Ipos, Finset.mem_filter] at hk1 hk2
            dsimp only at heq
            have h1 := Int.toNat_of_nonneg (by omega : 0 ≤ k1 - 2)
            have h2 := Int.toNat_of_nonneg (by omega : 0 ≤ k2 - 2)
            omega
        rw [hinj]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          simp only [Finset.mem_image, Ipos, I, Finset.mem_filter, Finset.mem_Icc] at hj
          rcases hj with ⟨k, ⟨⟨_, hkn⟩, hk2⟩, rfl⟩
          simp only [Finset.mem_range]
          omega
        · intro _ _ _; exact le_of_lt (Real.exp_pos _)
      have h2 := sum_exp_int_bound a ha_pos (n + 1)
      rw [Finset.sum_range_succ'] at h2
      have h0 : Real.exp (- a * ((0 : Nat) : ℝ) ^ 2) = 1 := by simp
      rw [h0] at h2
      linarith
    have hneg_le : Ineg.sum pairW ≤ (1 / 2) * Real.sqrt (Real.pi / a) := by
      have h1 : Ineg.sum pairW ≤
          (Finset.range n).sum (fun j => Real.exp (- a * (((j + 1 : Nat) : ℝ) ^ 2))) := by
        have hinj : Ineg.sum pairW =
            (Ineg.image (fun k : ℤ => (- k - 3).toNat)).sum
              (fun j => Real.exp (- a * (((j + 1 : Nat) : ℝ) ^ 2))) := by
          rw [Finset.sum_image]
          · apply Finset.sum_congr rfl
            intro k hk
            have hk3 : k ≤ -3 := (Finset.mem_filter.mp hk).2
            have hnot1 : ¬ (k = 0 ∨ k = -1 ∨ k = 1 ∨ k = -2) := by omega
            have hnot2 : ¬ (2 ≤ k) := by omega
            simp only [pairW, if_neg hnot1, if_neg hnot2, a]
            have hcast : (((- k - 3).toNat + 1 : Nat) : ℝ) = ((- k - 2 : ℤ) : ℝ) := by
              have hZ : (((- k - 3).toNat + 1 : Nat) : ℤ) = - k - 2 := by
                have := Int.toNat_of_nonneg (by omega : 0 ≤ - k - 3)
                omega
              exact_mod_cast hZ
            rw [hcast]
          · intro k1 hk1 k2 hk2 heq
            simp only [Finset.mem_coe, Ineg, Finset.mem_filter] at hk1 hk2
            dsimp only at heq
            have h1 := Int.toNat_of_nonneg (by omega : 0 ≤ - k1 - 3)
            have h2 := Int.toNat_of_nonneg (by omega : 0 ≤ - k2 - 3)
            omega
        rw [hinj]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          simp only [Finset.mem_image, Ineg, I, Finset.mem_filter, Finset.mem_Icc] at hj
          rcases hj with ⟨k, ⟨⟨hkl, _⟩, hk3⟩, rfl⟩
          simp only [Finset.mem_range]
          omega
        · intro _ _ _; exact le_of_lt (Real.exp_pos _)
      have h2 := sum_exp_int_bound a ha_pos (n + 1)
      rw [Finset.sum_range_succ'] at h2
      have h0 : Real.exp (- a * ((0 : Nat) : ℝ) ^ 2) = 1 := by simp
      rw [h0] at h2
      linarith
    have hsqrt_a : Real.sqrt (Real.pi / a) = (sX / 2) * Real.sqrt (2 * Real.pi / lam) := by
      have h1 : Real.pi / a = (sX / 2) ^ 2 * (2 * Real.pi / lam) := by
        simp only [a]; field_simp [ne_of_gt hlam_pos, ne_of_gt hsX_pos]
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    linarith
  exact le_trans hpair_sum (mul_le_mul_of_nonneg_left hsumW_le (by positivity))

lemma stein_const_bound (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    let δ := ε / 20
    (Real.sqrt 2 - ε) * ((Real.sqrt (2 / Real.pi) + δ / 2) * Real.sqrt 2 / (1 - δ)) ≤
      (1 - 2 * δ) / (1 + δ) * (4 / Real.sqrt (2 * Real.pi)) := by
  intro δ
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hδ_pos : 0 < δ := by positivity
  have hδ_small : δ < 1 / 20 := by simp only [δ]; linarith
  have hsq2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq2_le : Real.sqrt 2 ≤ 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hcoeff_pos : 0 < Real.sqrt 2 - ε := by linarith
  have h2pi_eq : Real.sqrt (2 / Real.pi) * Real.sqrt 2 = 2 / Real.sqrt Real.pi := by
    rw [← Real.sqrt_mul (by positivity)]
    have : 2 / Real.pi * 2 = 4 / Real.pi := by ring
    rw [this, Real.sqrt_div (by norm_num)]
    have : Real.sqrt 4 = 2 := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [this]
  have h4eq : 4 / Real.sqrt (2 * Real.pi) = 2 * Real.sqrt 2 / Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by norm_num)]
    have hne1 : Real.sqrt 2 ≠ 0 := by positivity
    have hne2 : Real.sqrt Real.pi ≠ 0 := by positivity
    field_simp [hne1, hne2]
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hpi_le : Real.sqrt Real.pi ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.sqrt_le_sqrt
    have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h4]; exact Real.pi_le_four
  have h1m : 0 < 1 - δ := by linarith only [hδ_small]
  have h1p : 0 < 1 + δ := by linarith only [hδ_pos]
  have hsp_pos : 0 < Real.sqrt Real.pi := by positivity
  rw [h4eq]
  rw [show (Real.sqrt (2 / Real.pi) + δ / 2) * Real.sqrt 2 =
    2 / Real.sqrt Real.pi + (δ / 2) * Real.sqrt 2 by rw [add_mul, h2pi_eq]]
  have hbound_mid : (δ / 2) * Real.sqrt 2 ≤ (3 / 2) * δ / Real.sqrt Real.pi := by
    rw [le_div_iff₀ hsp_pos]
    have hprod : Real.sqrt 2 * Real.sqrt Real.pi ≤ 3 := by
      nlinarith only [hsq2_le, hpi_le, hsp_pos]
    nlinarith only [hprod, hδ_pos]
  have h1 : (Real.sqrt 2 - ε) * ((2 / Real.sqrt Real.pi + (δ / 2) * Real.sqrt 2) / (1 - δ)) ≤
      (Real.sqrt 2 - ε) * (((2 + 3 / 2 * δ) / Real.sqrt Real.pi) / (1 - δ)) := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hcoeff_pos)
    apply div_le_div_of_nonneg_right _ (le_of_lt h1m)
    rw [add_div]; linarith only [hbound_mid]
  refine le_trans h1 ?_
  rw [show (Real.sqrt 2 - ε) * ((2 + 3 / 2 * δ) / Real.sqrt Real.pi / (1 - δ)) =
      ((Real.sqrt 2 - ε) * (2 + 3 / 2 * δ) / (1 - δ)) / Real.sqrt Real.pi by ring,
    show (1 - 2 * δ) / (1 + δ) * (2 * Real.sqrt 2 / Real.sqrt Real.pi) =
      ((1 - 2 * δ) * (2 * Real.sqrt 2) / (1 + δ)) / Real.sqrt Real.pi by ring]
  apply div_le_div_of_nonneg_right _ (le_of_lt hsp_pos)
  rw [div_le_div_iff₀ h1m h1p]
  have hε_eq : ε = 20 * δ := by simp only [δ]; ring
  rw [hε_eq]
  have hdiff : (1 - 2 * δ) * (2 * Real.sqrt 2) * (1 - δ) -
      (Real.sqrt 2 - 20 * δ) * (2 + 3 / 2 * δ) * (1 + δ) =
      (40 - 19 / 2 * Real.sqrt 2) * δ + (70 + 5 / 2 * Real.sqrt 2) * δ ^ 2 + 30 * δ ^ 3 := by ring
  have hd1 : 0 ≤ (40 - 19 / 2 * Real.sqrt 2) * δ := by nlinarith only [hsq2_le, hδ_pos]
  have hd2 : 0 ≤ (70 + 5 / 2 * Real.sqrt 2) * δ ^ 2 := by positivity
  have hd3 : 0 ≤ 30 * δ ^ 3 := by positivity
  linarith only [hdiff, hd1, hd2, hd3]

lemma single_board_small_var (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) {n : Nat} (hn1000 : 1000 ≤ n)
    (P : Finset (Fin n × Fin n)) (pmax : ℝ)
    (hpmax_int : ∀ z : ℤ,
      (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ => ((Finset.univ.filter (fun i : Fin n => (i, σ i) ∈ P)).card : ℤ) = z ∨
          ((Finset.univ.filter (fun i : Fin n => (i, σ i) ∈ P)).card : ℤ) = z + 1)).card : ℝ) /
        (n.factorial : ℝ) ≤ pmax)
    (hcb_bound : (((n / 2).choose ((n / 2) / 2) : ℝ) / (2 : ℝ) ^ (n / 2)) ≤
      (Real.sqrt (2 / Real.pi) + (ε / 20) / 2) / Real.sqrt ((n / 2 : Nat) : ℝ))
    (hvar_small : permVar P ≤ (n : ℝ) / 100) :
    (Real.sqrt 2 - ε) * (((n / 2).choose ((n / 2) / 2) : ℝ) / (2 : ℝ) ^ (n / 2)) ≤ pmax := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  let hitsNat : Equiv.Perm (Fin n) → Nat := fun σ => (Finset.univ.filter (fun i : Fin n => (i, σ i) ∈ P)).card
  let X := permX P
  have hX_eq : ∀ σ : Equiv.Perm (Fin n), X σ = (hitsNat σ : ℝ) := by
    intro σ
    simp only [X, permX, permA, hitsNat]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  let μ := permMu P
  let vX := permVar P
  set δ := ε / 20
  have hδ_def : δ = ε / 20 := rfl
  set Rrad : ℝ := Real.sqrt (n : ℝ) / 5
  have hRrad_def : Rrad = Real.sqrt (n : ℝ) / 5 := rfl
  have hRrad_pos : 0 < Rrad := by positivity
  set In := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => |X σ - μ| ≤ Rrad)
  set Out := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => Rrad < |X σ - μ|)
  have hcheb : (Out.card : ℝ) / (n.factorial : ℝ) ≤ 1 / 4 := by
    have h1 : (Out.card : ℝ) * Rrad ^ 2 ≤ ∑ σ : Equiv.Perm (Fin n), (X σ - μ) ^ 2 := by
      calc
        (Out.card : ℝ) * Rrad ^ 2 = Out.sum (fun _ => Rrad ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Out.sum (fun σ => (X σ - μ) ^ 2) := by
          apply Finset.sum_le_sum
          intro σ hσ
          have hlt := (Finset.mem_filter.mp hσ).2
          rw [← sq_abs (X σ - μ)]
          exact pow_le_pow_left₀ (le_of_lt hRrad_pos) (le_of_lt hlt) 2
        _ ≤ ∑ σ : Equiv.Perm (Fin n), (X σ - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    have hRsq : Rrad ^ 2 = (n : ℝ) / 25 := by
      simp only [Rrad]
      rw [div_pow, Real.sq_sqrt (le_of_lt hn_pos)]
      norm_num
    have h2 : (Out.card : ℝ) / (n.factorial : ℝ) * Rrad ^ 2 ≤ vX := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h1 (le_of_lt hfac_pos)
    rw [hRsq] at h2
    nlinarith
  have hIn_ge : (3 / 4 : ℝ) ≤ (In.card : ℝ) / (n.factorial : ℝ) := by
    have hd : Disjoint In Out := by
      rw [Finset.disjoint_left]; intro σ h1 h2
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hu : In ∪ Out = Finset.univ := by
      ext σ; simp only [In, Out, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_or_gt _ _
    have hs : (In.card : ℝ) + (Out.card : ℝ) = (n.factorial : ℝ) := by
      have hnat := Finset.card_union_of_disjoint hd
      rw [hu, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hnat
      exact_mod_cast hnat.symm
    have hdiv : (In.card : ℝ) / (n.factorial : ℝ) + (Out.card : ℝ) / (n.factorial : ℝ) = 1 := by
      rw [← add_div, hs, div_self (ne_of_gt hfac_pos)]
    linarith
  set m0 : ℤ := Int.floor (μ - Rrad)
  set K : Nat := Nat.ceil Rrad + 2
  have hcov_In : In ⊆ (Finset.range K).biUnion (fun t =>
      (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ => (hitsNat σ : ℤ) = m0 + 2 * (t : ℤ) ∨
          (hitsNat σ : ℤ) = m0 + 2 * (t : ℤ) + 1)) := by
    intro σ hσ
    have hbd := (Finset.mem_filter.mp hσ).2
    rw [hX_eq σ, abs_le] at hbd
    have hlow : (m0 : ℝ) ≤ (hitsNat σ : ℝ) :=
      le_trans (Int.floor_le (μ - Rrad)) (by linarith)
    have hlowZ : m0 ≤ (hitsNat σ : ℤ) := by exact_mod_cast hlow
    have hhi : (hitsNat σ : ℝ) < (m0 : ℝ) + 2 * Rrad + 1 := by
      linarith [Int.lt_floor_add_one (μ - Rrad)]
    set diff : Nat := ((hitsNat σ : ℤ) - m0).toNat
    have hdiff_eq : (diff : ℤ) = (hitsNat σ : ℤ) - m0 := Int.toNat_of_nonneg (by omega)
    have hdiff_r : (diff : ℝ) < 2 * Rrad + 1 := by
      have : (diff : ℝ) = (hitsNat σ : ℝ) - (m0 : ℝ) := by exact_mod_cast hdiff_eq
      linarith
    have hlt_K : diff / 2 < K := by
      have hceil : Rrad ≤ (Nat.ceil Rrad : ℝ) := Nat.le_ceil Rrad
      have hd_lt : (diff : ℝ) < 2 * (Nat.ceil Rrad : ℝ) + 1 := by linarith
      have hd_nat : diff < 2 * Nat.ceil Rrad + 1 := by exact_mod_cast hd_lt
      omega
    refine Finset.mem_biUnion.mpr ⟨diff / 2, Finset.mem_range.mpr hlt_K, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hIn_le : (In.card : ℝ) / (n.factorial : ℝ) ≤ (K : ℝ) * pmax := by
    have h1 : (In.card : ℝ) ≤ (Finset.range K).sum (fun t =>
        (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun σ => (hitsNat σ : ℤ) = m0 + 2 * (t : ℤ) ∨
            (hitsNat σ : ℤ) = m0 + 2 * (t : ℤ) + 1)).card : ℝ)) := by
      exact_mod_cast le_trans (Finset.card_le_card hcov_In) Finset.card_biUnion_le
    calc
      (In.card : ℝ) / (n.factorial : ℝ)
        ≤ ((Finset.range K).sum (fun t =>
            (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
              (fun σ => (hitsNat σ : ℤ) = m0 + 2 * (t : ℤ) ∨
                (hitsNat σ : ℤ) = m0 + 2 * (t : ℤ) + 1)).card : ℝ))) / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_right h1 (le_of_lt hfac_pos)
      _ = (Finset.range K).sum (fun t =>
            (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
              (fun σ => (hitsNat σ : ℤ) = m0 + 2 * (t : ℤ) ∨
                (hitsNat σ : ℤ) = m0 + 2 * (t : ℤ) + 1)).card : ℝ) / (n.factorial : ℝ)) :=
          sum_div_eq _ _ _
      _ ≤ (Finset.range K).sum (fun _ => pmax) := Finset.sum_le_sum (fun t _ => hpmax_int _)
      _ = (K : ℝ) * pmax := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hK_ub : (K : ℝ) ≤ Real.sqrt (n : ℝ) / 5 + 3 := by
    have hc : (Nat.ceil Rrad : ℝ) < Rrad + 1 := Nat.ceil_lt_add_one (le_of_lt hRrad_pos)
    have hK_r : (K : ℝ) = (Nat.ceil Rrad : ℝ) + 2 := by push_cast [K]; ring
    linarith [hRrad_def]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hp_ge : (3 / 4 : ℝ) / (Real.sqrt (n : ℝ) / 5 + 3) ≤ pmax := by
    calc
      (3 / 4 : ℝ) / (Real.sqrt (n : ℝ) / 5 + 3)
        ≤ (3 / 4 : ℝ) / (K : ℝ) := div_le_div_of_nonneg_left (by norm_num) hK_pos hK_ub
      _ ≤ ((In.card : ℝ) / (n.factorial : ℝ)) / (K : ℝ) :=
        div_le_div_of_nonneg_right hIn_ge (le_of_lt hK_pos)
      _ ≤ pmax := (div_le_iff₀ hK_pos).mpr (by linarith)
  have hsqrt_n_ge : (30 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 30)]
    apply Real.sqrt_le_sqrt
    have : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
    linarith
  have htarget_le : (Real.sqrt 2 - ε) * (((n / 2).choose ((n / 2) / 2) : ℝ) / (2 : ℝ) ^ (n / 2)) ≤
      (3 / 4 : ℝ) / (Real.sqrt (n : ℝ) / 5 + 3) := by
    have hsq_half_pos : 0 < Real.sqrt ((n / 2 : Nat) : ℝ) := by
      have : (0 : ℝ) < ((n / 2 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < n / 2)
      positivity
    have hhalf_ge : Real.sqrt (n : ℝ) * (7 / 10) ≤ Real.sqrt ((n / 2 : Nat) : ℝ) := by
      have h1 : (n : ℝ) * (49 / 100) ≤ ((n / 2 : Nat) : ℝ) := by
        have hnat : n ≤ 2 * (n / 2) + 1 := by omega
        have hr : (n : ℝ) ≤ 2 * ((n / 2 : Nat) : ℝ) + 1 := by exact_mod_cast hnat
        have h1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
        linarith
      calc
        Real.sqrt (n : ℝ) * (7 / 10) = Real.sqrt ((n : ℝ) * (49 / 100)) := by
          rw [Real.sqrt_mul (le_of_lt hn_pos)]
          have : Real.sqrt (49 / 100 : ℝ) = 7 / 10 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 10)]; norm_num
          rw [this]
        _ ≤ Real.sqrt ((n / 2 : Nat) : ℝ) := Real.sqrt_le_sqrt h1
    have h2pi_le : Real.sqrt (2 / Real.pi) ≤ 1 := by
      rw [← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      rw [div_le_iff₀ hpi]
      linarith [Real.two_le_pi]
    have hsq2_le : Real.sqrt 2 ≤ 15 / 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15 / 10)]
      apply Real.sqrt_le_sqrt
      norm_num
    have hδ_le : δ / 2 ≤ 5 / 100 := by linarith [hδ_def, hε1]
    calc
      (Real.sqrt 2 - ε) * (((n / 2).choose ((n / 2) / 2) : ℝ) / (2 : ℝ) ^ (n / 2))
        ≤ (15 / 10) * ((1 + 5 / 100) / (Real.sqrt (n : ℝ) * (7 / 10))) := by
          have hstep1 : (((n / 2).choose ((n / 2) / 2) : ℝ) / (2 : ℝ) ^ (n / 2)) ≤
              (1 + 5 / 100) / (Real.sqrt (n : ℝ) * (7 / 10)) := by
            calc
              _ ≤ (Real.sqrt (2 / Real.pi) + δ / 2) / Real.sqrt ((n / 2 : Nat) : ℝ) := hcb_bound
              _ ≤ (1 + 5 / 100) / Real.sqrt ((n / 2 : Nat) : ℝ) :=
                div_le_div_of_nonneg_right (by linarith) (le_of_lt hsq_half_pos)
              _ ≤ (1 + 5 / 100) / (Real.sqrt (n : ℝ) * (7 / 10)) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hhalf_ge
          exact mul_le_mul (by linarith) hstep1 (by positivity) (by norm_num)
      _ ≤ (3 / 4 : ℝ) / (Real.sqrt (n : ℝ) / 5 + 3) := by
          have h1 : (15 / 10 : ℝ) * ((1 + 5 / 100) / (Real.sqrt (n : ℝ) * (7 / 10))) =
              (9 / 4 : ℝ) / Real.sqrt (n : ℝ) := by
            have hne : Real.sqrt (n : ℝ) ≠ 0 := by positivity
            field_simp [hne]; ring
          rw [h1]
          have hpos1 : (0 : ℝ) < Real.sqrt (n : ℝ) := by positivity
          have hpos2 : (0 : ℝ) < Real.sqrt (n : ℝ) / 5 + 3 := by positivity
          rw [div_le_div_iff₀ hpos1 hpos2]
          nlinarith
  exact le_trans htarget_le hp_ge

lemma single_board_large_var (ε lam : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hlam_pos : 0 < lam)
    (hlam_ratio : 1 - ε / 20 ≤ Real.sqrt (lam / (1 + lam)))
    {n : Nat} (hn1000 : 1000 ≤ n) (P : Finset (Fin n × Fin n)) (pmax : ℝ) (hpmax_nn : 0 ≤ pmax)
    (hpmax_int : ∀ z : ℤ,
      (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ => ((Finset.univ.filter (fun i : Fin n => (i, σ i) ∈ P)).card : ℤ) = z ∨
          ((Finset.univ.filter (fun i : Fin n => (i, σ i) ∈ P)).card : ℤ) = z + 1)).card : ℝ) /
        (n.factorial : ℝ) ≤ pmax)
    (hcb_bound : (((n / 2).choose ((n / 2) / 2) : ℝ) / (2 : ℝ) ^ (n / 2)) ≤
      (Real.sqrt (2 / Real.pi) + (ε / 20) / 2) / Real.sqrt ((n / 2 : Nat) : ℝ))
    (hsqrt_n_big : (100 * ((4000 * (1 + 4 * lam + 64 * lam ^ 2) * Real.sqrt 2) * (Real.sqrt lam + 1) +
      100 * Real.sqrt lam + 100)) / (ε / 20) < Real.sqrt (n : ℝ))
    (hvar_gt : (n : ℝ) / 100 < permVar P) :
    (Real.sqrt 2 - ε) * (((n / 2).choose ((n / 2) / 2) : ℝ) / (2 : ℝ) ^ (n / 2)) ≤ pmax := by
  have hn100 : 100 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsq2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hcoeff_pos : 0 < Real.sqrt 2 - ε := by linarith
  set δ := ε / 20
  have hδ_def : δ = ε / 20 := rfl
  have hδ_pos : 0 < δ := by positivity
  set Cstein : ℝ := 4000 * (1 + 4 * lam + 64 * lam ^ 2) * Real.sqrt 2
  let X := permX P
  let μ := permMu P
  let vX := permVar P
  have hvX_ub : vX ≤ (n : ℝ) ^ 2 / (4 * ((n - 1 : Nat) : ℝ)) := perm_hits_var_ub (by omega) P
  set sX : ℝ := Real.sqrt vX
  have hsX_pos : 0 < sX := Real.sqrt_pos.mpr (by linarith)
  let W : Equiv.Perm (Fin n) → ℝ := fun σ => (X σ - μ) / sX
  have hφ_err := perm_hits_char_err hn100 P hvar_gt
  have hEexp_lb := perm_hits_Eexp_lb (by omega) W lam hlam_pos hφ_err
  have hEexp_ub := perm_hits_Eexp_ub (by omega) P lam sX pmax hlam_pos hsX_pos hpmax_nn hpmax_int
  have hcomb : 1 / Real.sqrt (1 + lam) - Cstein / Real.sqrt (n : ℝ) ≤
      pmax * (4 + (sX / 2) * Real.sqrt (2 * Real.pi / lam)) :=
    le_trans hEexp_lb hEexp_ub
  have hsX_ub : sX ≤ Real.sqrt (n : ℝ) / 2 * (1 + δ / 4) := by
    have h1 : vX ≤ ((Real.sqrt (n : ℝ) / 2) * (1 + δ / 4)) ^ 2 := by
      have hsq : ((Real.sqrt (n : ℝ) / 2) * (1 + δ / 4)) ^ 2 = ((n : ℝ) / 4) * (1 + δ / 4) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt hn_pos)]; ring
      rw [hsq]
      have hn1_pos : (0 : ℝ) < ((n - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hc : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      have h2 : (n : ℝ) ^ 2 / (4 * ((n - 1 : Nat) : ℝ)) ≤ ((n : ℝ) / 4) * (1 + δ / 4) ^ 2 := by
        rw [div_le_iff₀ (by positivity), hc]
        have h100_n : 100 / δ < (n : ℝ) := by
          have hbig2 : 100 / δ < Real.sqrt (n : ℝ) := by
            have hC_nn : 0 ≤ Cstein := by positivity
            have hrl_nn : 0 ≤ Real.sqrt lam := by positivity
            have hle100 : 100 ≤ 100 * (Cstein * (Real.sqrt lam + 1) + 100 * Real.sqrt lam + 100) := by
              nlinarith only [hC_nn, hrl_nn]
            exact lt_of_le_of_lt (div_le_div_of_nonneg_right hle100 (le_of_lt hδ_pos)) hsqrt_n_big
          have hsn1 : 1 ≤ Real.sqrt (n : ℝ) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
          nlinarith only [hbig2, hsn1, Real.sq_sqrt (le_of_lt hn_pos)]
        have hmul : 100 < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp h100_n
        have hδ_lt : δ < 1 := by linarith [hδ_def, hε1]
        have hnd : 100 * (n : ℝ) < (n : ℝ) * ((n : ℝ) * δ) := by nlinarith only [hmul, hn_pos]
        nlinarith only [hnd, hmul, hn_pos, hδ_pos, hδ_lt, sq_nonneg δ]
      exact le_trans hvX_ub h2
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt (n : ℝ) / 2 * (1 + δ / 4))]
    exact Real.sqrt_le_sqrt h1
  have hnum_lb : (1 - 2 * δ) / Real.sqrt lam ≤ 1 / Real.sqrt (1 + lam) - Cstein / Real.sqrt (n : ℝ) := by
    have h1 : (1 - δ) / Real.sqrt lam ≤ 1 / Real.sqrt (1 + lam) := by
      have heq : Real.sqrt (lam / (1 + lam)) / Real.sqrt lam = 1 / Real.sqrt (1 + lam) := by
        rw [Real.sqrt_div (le_of_lt hlam_pos)]
        have hne1 : Real.sqrt lam ≠ 0 := by positivity
        have hne2 : Real.sqrt (1 + lam) ≠ 0 := by positivity
        field_simp [hne1, hne2]
      rw [← heq]
      exact div_le_div_of_nonneg_right hlam_ratio (by positivity)
    have h2 : Cstein / Real.sqrt (n : ℝ) ≤ δ / Real.sqrt lam := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : Cstein * Real.sqrt lam < Real.sqrt (n : ℝ) * δ := by
        have hCS : Cstein * Real.sqrt lam ≤ 100 * (Cstein * (Real.sqrt lam + 1) + 100 * Real.sqrt lam + 100) := by
          have hC_nn : 0 ≤ Cstein := by positivity
          have hsq_pos : 0 ≤ Real.sqrt lam := by positivity
          nlinarith only [hC_nn, hsq_pos]
        have hmul : 100 * (Cstein * (Real.sqrt lam + 1) + 100 * Real.sqrt lam + 100) < Real.sqrt (n : ℝ) * δ :=
          (div_lt_iff₀ hδ_pos).mp hsqrt_n_big
        linarith only [hCS, hmul]
      linarith only [this]
    have : (1 - 2 * δ) / Real.sqrt lam = (1 - δ) / Real.sqrt lam - δ / Real.sqrt lam := by ring
    linarith only [this, h1, h2]
  have hden_ub : 4 + (sX / 2) * Real.sqrt (2 * Real.pi / lam) ≤
      (1 + δ) * (Real.sqrt (n : ℝ) / 4) * Real.sqrt (2 * Real.pi / lam) := by
    have h1 : (sX / 2) * Real.sqrt (2 * Real.pi / lam) ≤
        (1 + δ / 4) * (Real.sqrt (n : ℝ) / 4) * Real.sqrt (2 * Real.pi / lam) := by
      have := mul_le_mul_of_nonneg_right hsX_ub (by positivity : (0 : ℝ) ≤ (1 / 2) * Real.sqrt (2 * Real.pi / lam))
      linarith only [this]
    have h2 : (4 : ℝ) ≤ (3 * δ / 4) * (Real.sqrt (n : ℝ) / 4) * Real.sqrt (2 * Real.pi / lam) := by
      have hpi2 : 2 ≤ Real.sqrt (2 * Real.pi) := by
        have h4 : (4 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.two_le_pi]
        calc
          (2 : ℝ) = Real.sqrt 4 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt h4
      have hsq_div : 2 / Real.sqrt lam ≤ Real.sqrt (2 * Real.pi / lam) := by
        rw [Real.sqrt_div (by positivity)]
        exact div_le_div_of_nonneg_right hpi2 (by positivity)
      have hbig : 100 * Real.sqrt lam / δ < Real.sqrt (n : ℝ) := by
        have hC_nn : 0 ≤ Cstein := by positivity
        have hrl_nn : 0 ≤ Real.sqrt lam := by positivity
        have hle100 : 100 * Real.sqrt lam ≤ 100 * (Cstein * (Real.sqrt lam + 1) + 100 * Real.sqrt lam + 100) := by
          nlinarith only [hC_nn, hrl_nn]
        exact lt_of_le_of_lt (div_le_div_of_nonneg_right hle100 (le_of_lt hδ_pos)) hsqrt_n_big
      have hmul : 100 * Real.sqrt lam < Real.sqrt (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hbig
      have hstep : 4 ≤ (3 * δ / 4) * (Real.sqrt (n : ℝ) / 4) * (2 / Real.sqrt lam) := by
        have hrl_pos : (0 : ℝ) < Real.sqrt lam := by positivity
        rw [show (3 * δ / 4) * (Real.sqrt (n : ℝ) / 4) * (2 / Real.sqrt lam) =
          (3 * (Real.sqrt (n : ℝ) * δ)) / (8 * Real.sqrt lam) by ring,
          le_div_iff₀ (by positivity)]
        linarith only [hmul, hrl_pos]
      exact le_trans hstep (mul_le_mul_of_nonneg_left hsq_div (by positivity))
    linarith only [h1, h2]
  have hpmax_main : (1 - 2 * δ) / (1 + δ) * (4 / (Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ))) ≤ pmax := by
    have hden_pos : 0 < (1 + δ) * (Real.sqrt (n : ℝ) / 4) * Real.sqrt (2 * Real.pi / lam) := by positivity
    have h1 : (1 - 2 * δ) / Real.sqrt lam ≤ pmax * ((1 + δ) * (Real.sqrt (n : ℝ) / 4) * Real.sqrt (2 * Real.pi / lam)) :=
      le_trans hnum_lb (le_trans hcomb (mul_le_mul_of_nonneg_left hden_ub hpmax_nn))
    have h2 := (div_le_iff₀ hden_pos).mpr h1
    have heq : ((1 - 2 * δ) / Real.sqrt lam) / ((1 + δ) * (Real.sqrt (n : ℝ) / 4) * Real.sqrt (2 * Real.pi / lam)) =
        (1 - 2 * δ) / (1 + δ) * (4 / (Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ))) := by
      rw [Real.sqrt_div (by positivity)]
      have hne1 : Real.sqrt lam ≠ 0 := by positivity
      have hne2 : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
      have hne3 : Real.sqrt (n : ℝ) ≠ 0 := by positivity
      have hne4 : (1 + δ : ℝ) ≠ 0 := by positivity
      field_simp [hne1, hne2, hne3, hne4]
    rw [← heq]
    exact h2
  have htarget_le : (Real.sqrt 2 - ε) * (((n / 2).choose ((n / 2) / 2) : ℝ) / (2 : ℝ) ^ (n / 2)) ≤
      (1 - 2 * δ) / (1 + δ) * (4 / (Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ))) := by
    have hhalf_ge : Real.sqrt (n : ℝ) / Real.sqrt 2 * (1 - δ) ≤ Real.sqrt ((n / 2 : Nat) : ℝ) := by
      have h1 : ((n : ℝ) / 2) * (1 - δ) ^ 2 ≤ ((n / 2 : Nat) : ℝ) := by
        have hnat : n ≤ 2 * (n / 2) + 1 := by omega
        have hr : (n : ℝ) ≤ 2 * ((n / 2 : Nat) : ℝ) + 1 := by exact_mod_cast hnat
        have hbig : 100 / δ < Real.sqrt (n : ℝ) := by
          have hC_nn : 0 ≤ Cstein := by positivity
          have hrl_nn : 0 ≤ Real.sqrt lam := by positivity
          have hle100 : 100 ≤ 100 * (Cstein * (Real.sqrt lam + 1) + 100 * Real.sqrt lam + 100) := by
            nlinarith only [hC_nn, hrl_nn]
          exact lt_of_le_of_lt (div_le_div_of_nonneg_right hle100 (le_of_lt hδ_pos)) hsqrt_n_big
        have h100_n : 100 < (n : ℝ) * δ := by
          have hsn1 : 1 ≤ Real.sqrt (n : ℝ) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
          have h1 := (div_lt_iff₀ hδ_pos).mp hbig
          nlinarith only [h1, hsn1, hδ_pos, Real.sq_sqrt (le_of_lt hn_pos)]
        have hδ_lt : δ < 1 := by linarith [hδ_def, hε1]
        nlinarith only [hr, h100_n, hn_pos, hδ_pos, hδ_lt]
      have hnn : 0 ≤ Real.sqrt (n : ℝ) / Real.sqrt 2 * (1 - δ) := by
        have : 0 ≤ 1 - δ := by linarith [hδ_def, hε1]
        positivity
      rw [← Real.sqrt_sq hnn]
      apply Real.sqrt_le_sqrt
      rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt hn_pos), Real.sq_sqrt (by norm_num)]
      exact h1
    have hcb_le2 : (((n / 2).choose ((n / 2) / 2) : ℝ) / (2 : ℝ) ^ (n / 2)) ≤
        (Real.sqrt (2 / Real.pi) + δ / 2) / (Real.sqrt (n : ℝ) / Real.sqrt 2 * (1 - δ)) :=
      le_trans hcb_bound (div_le_div_of_nonneg_left (by positivity)
        (by have h1m0 : 0 < 1 - δ := (by linarith [hδ_def, hε1]); positivity) hhalf_ge)
    have hsimp_rhs : (Real.sqrt (2 / Real.pi) + δ / 2) / (Real.sqrt (n : ℝ) / Real.sqrt 2 * (1 - δ)) =
        ((Real.sqrt (2 / Real.pi) + δ / 2) * Real.sqrt 2 / (1 - δ)) / Real.sqrt (n : ℝ) := by
      have hne1 : Real.sqrt 2 ≠ 0 := by positivity
      have hne2 : Real.sqrt (n : ℝ) ≠ 0 := by positivity
      have hne3 : (1 - δ : ℝ) ≠ 0 := by linarith [hδ_def, hε1]
      field_simp [hne1, hne2, hne3]
    have hsimp_main : (1 - 2 * δ) / (1 + δ) * (4 / (Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ))) =
        ((1 - 2 * δ) / (1 + δ) * (4 / Real.sqrt (2 * Real.pi))) / Real.sqrt (n : ℝ) := by ring
    have hconst_le : (Real.sqrt 2 - ε) * ((Real.sqrt (2 / Real.pi) + δ / 2) * Real.sqrt 2 / (1 - δ)) ≤
        (1 - 2 * δ) / (1 + δ) * (4 / Real.sqrt (2 * Real.pi)) :=
      stein_const_bound ε hε hε1
    rw [hsimp_rhs] at hcb_le2
    rw [hsimp_main]
    calc
      (Real.sqrt 2 - ε) * (((n / 2).choose ((n / 2) / 2) : ℝ) / (2 : ℝ) ^ (n / 2))
        ≤ (Real.sqrt 2 - ε) * (((Real.sqrt (2 / Real.pi) + δ / 2) * Real.sqrt 2 / (1 - δ)) / Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hcb_le2 (le_of_lt hcoeff_pos)
      _ = ((Real.sqrt 2 - ε) * ((Real.sqrt (2 / Real.pi) + δ / 2) * Real.sqrt 2 / (1 - δ))) / Real.sqrt (n : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hconst_le (by positivity)
  exact le_trans htarget_le hpmax_main

lemma single_board_hit_pair (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ n₀ : Nat, 100 ≤ n₀ ∧ ∀ n : Nat, n₀ ≤ n → ∀ P : Finset (Fin n × Fin n),
      ∃ h : Nat,
        (Real.sqrt 2 - ε) * (n.factorial : ℝ) *
          (((n / 2).choose ((n / 2) / 2) : ℝ) / (2 : ℝ) ^ (n / 2)) ≤
        (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ =>
          let hits := (Finset.univ.filter (fun i : Fin n => (i, σ i) ∈ P)).card
          hits = h ∨ hits = h + 1)).card : ℝ) := by
  set δ := ε / 20
  have hδ_pos : 0 < δ := by positivity
  set lam : ℝ := (10 / δ) ^ 2 + 1
  have hlam_pos : 0 < lam := by positivity
  have hδ_def : δ = ε / 20 := rfl
  have hlam_ratio : 1 - δ ≤ Real.sqrt (lam / (1 + lam)) := by
    have h1 : (1 - δ) ^ 2 ≤ lam / (1 + lam) := by
      have hden : 0 < 1 + lam := by linarith
      rw [le_div_iff₀ hden]
      have hlam_ge : 100 / δ ^ 2 ≤ lam := by
        have : (10 / δ) ^ 2 = 100 / δ ^ 2 := by ring
        linarith
      have hmul : 100 ≤ lam * δ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mp hlam_ge
      have hδ_lt : δ < 1 := by linarith [hδ_def, hε1]
      nlinarith
    have hnn : 0 ≤ 1 - δ := by linarith [hδ_def, hε1]
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt h1
  have hcb_tendsto : Filter.Tendsto
      (fun n : Nat => Real.sqrt ((n / 2 : Nat) : ℝ) *
        (((n / 2).choose ((n / 2) / 2) : ℝ) / (2 : ℝ) ^ (n / 2)))
      Filter.atTop (nhds (Real.sqrt (2 / Real.pi))) := by
    have hdiv : Filter.Tendsto (fun n : Nat => n / 2) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      exact ⟨2 * b, fun n hn => by omega⟩
    exact central_binom_ratio_asymp.comp hdiv
  rw [Metric.tendsto_atTop] at hcb_tendsto
  obtain ⟨Ncb, hNcb⟩ := hcb_tendsto (δ / 2) (by positivity)
  set Cstein : ℝ := 4000 * (1 + 4 * lam + 64 * lam ^ 2) * Real.sqrt 2
  obtain ⟨Nbig, hNbig⟩ := exists_nat_gt (((100 * (Cstein * (Real.sqrt lam + 1) + 100 * Real.sqrt lam + 100)) / δ) ^ 2)
  refine ⟨max 1000 (max Ncb (Nbig + 100)), by omega, ?_⟩
  intro n hn P
  have hn1000 : 1000 ≤ n := le_trans (le_max_left _ _) hn
  have hnNcb : Ncb ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnNbig : Nbig + 100 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  let hitsNat : Equiv.Perm (Fin n) → Nat := fun σ => (Finset.univ.filter (fun i : Fin n => (i, σ i) ∈ P)).card
  have hcb_bound : (((n / 2).choose ((n / 2) / 2) : ℝ) / (2 : ℝ) ^ (n / 2)) ≤
      (Real.sqrt (2 / Real.pi) + δ / 2) / Real.sqrt ((n / 2 : Nat) : ℝ) := by
    have hdist := hNcb n hnNcb
    rw [Real.dist_eq] at hdist
    have hpos : (0 : ℝ) < Real.sqrt ((n / 2 : Nat) : ℝ) := by
      have : (0 : ℝ) < ((n / 2 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < n / 2)
      positivity
    have hle := (abs_sub_le_iff.mp (le_of_lt hdist)).1
    exact (le_div_iff₀ hpos).mpr (by linarith)
  set pairCnt : Nat → Nat := fun h =>
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun σ => hitsNat σ = h ∨ hitsNat σ = h + 1)).card
  have hpair_ne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨hbest, _, hhbest_max⟩ := Finset.exists_max_image (Finset.range (n + 1)) pairCnt hpair_ne
  set pmax : ℝ := (pairCnt hbest : ℝ) / (n.factorial : ℝ)
  have hpmax_ge : ∀ h : Nat, ((pairCnt h : ℝ) / (n.factorial : ℝ)) ≤ pmax := by
    intro h
    by_cases hle : h ≤ n
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hhbest_max h (Finset.mem_range.mpr (by omega)))
        (le_of_lt hfac_pos)
    · have hz : pairCnt h = 0 := by
        unfold pairCnt
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro σ _
        have hle_n : hitsNat σ ≤ n := by
          have := Finset.card_le_univ (Finset.univ.filter (fun i : Fin n => (i, σ i) ∈ P))
          simpa using this
        omega
      rw [hz, Nat.cast_zero, zero_div]
      positivity
  have hpmax_int : ∀ z : ℤ,
      (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ => (hitsNat σ : ℤ) = z ∨ (hitsNat σ : ℤ) = z + 1)).card : ℝ) /
        (n.factorial : ℝ) ≤ pmax := by
    intro z
    by_cases hz : 0 ≤ z
    · lift z to Nat using hz
      have hfeq : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun σ => (hitsNat σ : ℤ) = (z : ℤ) ∨ (hitsNat σ : ℤ) = (z : ℤ) + 1) =
          (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun σ => hitsNat σ = z ∨ hitsNat σ = z + 1) := by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfeq]
      exact hpmax_ge z
    · by_cases hz1 : z = -1
      · subst hz1
        have hsub : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ => (hitsNat σ : ℤ) = -1 ∨ (hitsNat σ : ℤ) = -1 + 1) ⊆
            (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ => hitsNat σ = 0 ∨ hitsNat σ = 0 + 1) := by
          intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          omega
        exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
          (le_of_lt hfac_pos)) (hpmax_ge 0)
      · have hemp : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ => (hitsNat σ : ℤ) = z ∨ (hitsNat σ : ℤ) = z + 1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro σ _
          omega
        rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
        positivity
  refine ⟨hbest, ?_⟩
  suffices hpmax_lb : (Real.sqrt 2 - ε) * (((n / 2).choose ((n / 2) / 2) : ℝ) / (2 : ℝ) ^ (n / 2)) ≤ pmax by
    have hmul := mul_le_mul_of_nonneg_right hpmax_lb (le_of_lt hfac_pos)
    have heq : pmax * (n.factorial : ℝ) = (pairCnt hbest : ℝ) := div_mul_cancel₀ _ (ne_of_gt hfac_pos)
    rw [heq] at hmul
    have hl : (Real.sqrt 2 - ε) * (n.factorial : ℝ) *
        (((n / 2).choose ((n / 2) / 2) : ℝ) / (2 : ℝ) ^ (n / 2)) =
        (Real.sqrt 2 - ε) * (((n / 2).choose ((n / 2) / 2) : ℝ) / (2 : ℝ) ^ (n / 2)) *
        (n.factorial : ℝ) := by ring
    rw [hl]
    exact hmul
  by_cases hvar_small : permVar P ≤ (n : ℝ) / 100
  · exact single_board_small_var ε hε hε1 hn1000 P pmax hpmax_int hcb_bound hvar_small
  · have hsqrt_n_big : (100 * (Cstein * (Real.sqrt lam + 1) + 100 * Real.sqrt lam + 100)) / δ < Real.sqrt (n : ℝ) := by
      have h1 : ((100 * (Cstein * (Real.sqrt lam + 1) + 100 * Real.sqrt lam + 100)) / δ) ^ 2 < (n : ℝ) := by
        have hnat : (Nbig : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : Nbig < n)
        linarith
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (100 * (Cstein * (Real.sqrt lam + 1) + 100 * Real.sqrt lam + 100)) / δ)]
      exact Real.sqrt_lt_sqrt (by positivity) h1
    exact single_board_large_var ε lam hε hε1 hlam_pos hlam_ratio hn1000 P pmax (by positivity)
      hpmax_int hcb_bound hsqrt_n_big (lt_of_not_ge hvar_small)

def orbitOf {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  (Finset.range (n + 1)).image (fun k => (π ^ k) x)
lemma orbit_period {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    ∃ d : Nat, 0 < d ∧ d ≤ n ∧ (π ^ d) x = x := by
  have hnot_inj : ¬ Set.InjOn (fun k : Nat => (π ^ k) x) (Finset.range (n + 1) : Set Nat) := by
    intro hinj
    have hle := Finset.card_le_card_of_injOn (fun k => (π ^ k) x)
      (fun _ _ => Finset.mem_univ _) hinj
    rw [Finset.card_range, Finset.card_univ, Fintype.card_fin] at hle
    omega
  simp only [Set.InjOn, Finset.mem_coe, Finset.mem_range, not_forall] at hnot_inj
  rcases hnot_inj with ⟨a, ha, b, hb, heq, hne⟩
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨b - a, by omega, by omega, ?_⟩
    have hpow : π ^ b = π ^ a * π ^ (b - a) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
    rw [hpow, Equiv.Perm.mul_apply] at heq
    exact (π ^ a).injective heq.symm
  · refine ⟨a - b, by omega, by omega, ?_⟩
    have hpow : π ^ a = π ^ b * π ^ (a - b) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
    rw [hpow, Equiv.Perm.mul_apply] at heq
    exact (π ^ b).injective heq

lemma pow_mem_orbit {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n) (m : Nat) :
    (π ^ m) x ∈ orbitOf π x := by
  obtain ⟨d, hdpos, hdle, hper⟩ := orbit_period π x
  have hmul : ∀ q : Nat, (π ^ (d * q)) x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
  have hmod : (π ^ m) x = (π ^ (m % d)) x := by
    have hdiv : m = m % d + d * (m / d) := by have := Nat.div_add_mod m d; omega
    conv_lhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, hmul]
  rw [hmod]
  exact Finset.mem_image.mpr ⟨m % d, Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.mod_lt m hdpos)
    (by omega)), rfl⟩

lemma mem_orbit_self {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    x ∈ orbitOf π x := by
  simpa using pow_mem_orbit π x 0

lemma orbit_eq_of_mem {n : Nat} (π : Equiv.Perm (Fin n)) {x y : Fin n}
    (hy : y ∈ orbitOf π x) : orbitOf π y = orbitOf π x := by
  simp only [orbitOf, Finset.mem_image, Finset.mem_range] at hy
  rcases hy with ⟨k, _, rfl⟩
  obtain ⟨d, hdpos, _, hper⟩ := orbit_period π x
  have hback : ∃ r : Nat, (π ^ r) ((π ^ k) x) = x := by
    have hmul : ∀ q : Nat, (π ^ (d * q)) x = x := by
      intro q
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
    refine ⟨d * (k + 1) - k, ?_⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add]
    have hge : k ≤ d * (k + 1) := by
      calc k ≤ 1 * (k + 1) := by omega
        _ ≤ d * (k + 1) := Nat.mul_le_mul_right _ hdpos
    rw [Nat.sub_add_cancel hge]
    exact hmul (k + 1)
  rcases hback with ⟨r, hr⟩
  ext z
  constructor
  · intro hz
    simp only [orbitOf, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with ⟨m, _, rfl⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add]
    exact pow_mem_orbit π x (m + k)
  · intro hz
    simp only [orbitOf, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with ⟨m, _, rfl⟩
    have hz' : (π ^ m) x = (π ^ (m + r)) ((π ^ k) x) := by
      rw [pow_add, Equiv.Perm.mul_apply, hr]
    rw [hz']
    exact pow_mem_orbit π ((π ^ k) x) (m + r)

lemma orbit_disjoint_of_ne {n : Nat} (π : Equiv.Perm (Fin n)) {x y : Fin n}
    (hne : orbitOf π x ≠ orbitOf π y) : Disjoint (orbitOf π x) (orbitOf π y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  exact hne ((orbit_eq_of_mem π hzx).symm.trans (orbit_eq_of_mem π hzy))

lemma two_mul_orbits_le_move {n : Nat} (π : Equiv.Perm (Fin n)) :
    2 * ((Finset.univ.filter (fun x : Fin n => π x ≠ x)).image (orbitOf π)).card ≤
      (Finset.univ.filter (fun x : Fin n => π x ≠ x)).card := by
  set Move := (Finset.univ : Finset (Fin n)).filter (fun x => π x ≠ x)
  set Orbs := Move.image (orbitOf π)
  have hpart : Orbs.biUnion id = Move := by
    ext z
    simp only [Orbs, Move, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, id_eq]
    constructor
    · rintro ⟨O, ⟨x, hne, rfl⟩, hzO⟩
      simp only [orbitOf, Finset.mem_image, Finset.mem_range] at hzO
      rcases hzO with ⟨k, _, rfl⟩
      intro heq
      apply hne
      have h1 : (π ^ k) (π x) = (π ^ k) x := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
        exact heq
      exact (π ^ k).injective h1
    · intro hz
      exact ⟨orbitOf π z, ⟨z, hz, rfl⟩, mem_orbit_self π z⟩
  have hdisj : Set.PairwiseDisjoint (Orbs : Set (Finset (Fin n))) id := by
    intro O1 hO1 O2 hO2 hne
    simp only [Finset.mem_coe, Orbs, Finset.mem_image] at hO1 hO2
    rcases hO1 with ⟨x1, _, rfl⟩
    rcases hO2 with ⟨x2, _, rfl⟩
    exact orbit_disjoint_of_ne π hne
  have hsum : Move.card = Orbs.sum Finset.card := by
    rw [← hpart, Finset.card_biUnion hdisj]
    rfl
  rw [hsum]
  calc
    2 * Orbs.card = Orbs.sum (fun _ => 2) := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ Orbs.sum Finset.card := by
      apply Finset.sum_le_sum
      intro O hO
      simp only [Orbs, Move, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hO
      rcases hO with ⟨x, hne, rfl⟩
      have hsub : ({x, π x} : Finset (Fin n)) ⊆ orbitOf π x := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_orbit_self π z
        · simpa using pow_mem_orbit π x 1
      have hpair : ({x, π x} : Finset (Fin n)).card = 2 :=
        Finset.card_pair (Ne.symm hne)
      rw [← hpair]
      exact Finset.card_le_card hsub

lemma fiber_board_hit_pair_le {n m N : Nat} (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
    (p : Fin m × (Fin n × Fin n) → Fin N) (D S I O : Finset (Fin N))
    (hBip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (hSound : ∀ C : Finset (Fin N),
      ((∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
        (∀ E : Finset (Fin N), (∀ e ∈ G, e.1 ∈ E ∨ e.2 ∈ E) → C.sum w ≤ E.sum w) ∧ I ⊆ C ∧ Disjoint O C) →
      ∃ σ : Fin m → Equiv.Perm (Fin n), ∀ t i j, p (t, i, j) ∈ C ↔ σ t i = j)
    (Z : Finset (Fin N)) (hZD : Z ⊆ D) (t : Fin m) (h : Nat) :
    let P := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => p (t, e) ∈ S \ D)
    let Proj := cfilter (fun σ : Equiv.Perm (Fin n) =>
      ∃ C : Finset (Fin N),
        ((∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
          (∀ E : Finset (Fin N), (∀ e ∈ G, e.1 ∈ E ∨ e.2 ∈ E) → C.sum w ≤ E.sum w) ∧ I ⊆ C ∧ Disjoint O C) ∧
        C ∩ D = Z ∧ ∀ i j, p (t, i, j) ∈ C ↔ σ i = j) Finset.univ
    (Proj.filter (fun σ =>
      let hits := (Finset.univ.filter (fun i : Fin n => (i, σ i) ∈ P)).card
      hits = h ∨ hits = h + 1)).card ≤ (n / 2).choose ((n / 2) / 2) := by
  intro P Proj
  by_cases hemp : Proj = ∅
  · simp [hemp]
  · set A := S \ D
    let sel : Finset (Fin N) → Prop := fun C =>
      (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
      (∀ E : Finset (Fin N), (∀ e ∈ G, e.1 ∈ E ∨ e.2 ∈ E) → C.sum w ≤ E.sum w) ∧
      I ⊆ C ∧ Disjoint O C
    let mix1 : Finset (Fin N) → Finset (Fin N) → Finset (Fin N) :=
      fun C1 C2 => ((C1 ∩ C2) ∩ A) ∪ ((C1 ∪ C2) \ A)
    let mix2 : Finset (Fin N) → Finset (Fin N) → Finset (Fin N) :=
      fun C1 C2 => ((C1 ∪ C2) ∩ A) ∪ ((C1 ∩ C2) \ A)
    have hmix_closed : ∀ C1 C2 : Finset (Fin N),
        sel C1 → C1 ∩ D = Z → sel C2 → C2 ∩ D = Z →
        (sel (mix1 C1 C2) ∧ mix1 C1 C2 ∩ D = Z) ∧ (sel (mix2 C1 C2) ∧ mix2 C1 C2 ∩ D = Z) := by
      intro C1 C2 hC1 hZ1 hC2 hZ2
      have hD_iff : ∀ u ∈ D, (u ∈ C1 ↔ u ∈ Z) ∧ (u ∈ C2 ↔ u ∈ Z) := by
        intro u hu
        constructor
        · rw [← hZ1]; simp [hu]
        · rw [← hZ2]; simp [hu]
      have hD_notA : ∀ u ∈ D, u ∉ A := fun u hu huA => (Finset.mem_sdiff.mp huA).2 hu
      have hcov1 : ∀ e ∈ G, e.1 ∈ mix1 C1 C2 ∨ e.2 ∈ mix1 C1 C2 := by
        intro e he
        by_cases h1D : e.1 ∈ D
        · by_cases h1Z : e.1 ∈ Z
          · left
            simp only [mix1, Finset.mem_union, Finset.mem_sdiff]
            exact Or.inr ⟨Or.inl ((hD_iff e.1 h1D).1.mpr h1Z), hD_notA e.1 h1D⟩
          · right
            have h21 : e.2 ∈ C1 := (hC1.1 e he).resolve_left (fun hm => h1Z ((hD_iff e.1 h1D).1.mp hm))
            have h22 : e.2 ∈ C2 := (hC2.1 e he).resolve_left (fun hm => h1Z ((hD_iff e.1 h1D).2.mp hm))
            by_cases h2A : e.2 ∈ A
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h21, h22⟩, h2A⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h21, h2A⟩)
        · by_cases h2D : e.2 ∈ D
          · by_cases h2Z : e.2 ∈ Z
            · right
              simp only [mix1, Finset.mem_union, Finset.mem_sdiff]
              exact Or.inr ⟨Or.inl ((hD_iff e.2 h2D).1.mpr h2Z), hD_notA e.2 h2D⟩
            · left
              have h11 : e.1 ∈ C1 := (hC1.1 e he).resolve_right (fun hm => h2Z ((hD_iff e.2 h2D).1.mp hm))
              have h12 : e.1 ∈ C2 := (hC2.1 e he).resolve_right (fun hm => h2Z ((hD_iff e.2 h2D).2.mp hm))
              by_cases h1A : e.1 ∈ A
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h11, h12⟩, h1A⟩)
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h11, h1A⟩)
          · have hb := hBip e he h1D h2D
            by_cases h1S : e.1 ∈ S
            · have h1A : e.1 ∈ A := Finset.mem_sdiff.mpr ⟨h1S, h1D⟩
              have h2nA : e.2 ∉ A := fun hm => (hb.mp h1S) (Finset.mem_sdiff.mp hm).1
              by_cases h11 : e.1 ∈ C1
              · by_cases h12 : e.1 ∈ C2
                · left; exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h11, h12⟩, h1A⟩)
                · right
                  exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ((hC2.1 e he).resolve_left h12), h2nA⟩)
              · right
                exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ((hC1.1 e he).resolve_left h11), h2nA⟩)
            · have h1nA : e.1 ∉ A := fun hm => h1S (Finset.mem_sdiff.mp hm).1
              have h2S : e.2 ∈ S := by tauto
              have h2A : e.2 ∈ A := Finset.mem_sdiff.mpr ⟨h2S, h2D⟩
              by_cases h21 : e.2 ∈ C1
              · by_cases h22 : e.2 ∈ C2
                · right; exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h21, h22⟩, h2A⟩)
                · left
                  exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ((hC2.1 e he).resolve_right h22), h1nA⟩)
              · left
                exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ((hC1.1 e he).resolve_right h21), h1nA⟩)
      have hcov2 : ∀ e ∈ G, e.1 ∈ mix2 C1 C2 ∨ e.2 ∈ mix2 C1 C2 := by
        intro e he
        by_cases h1D : e.1 ∈ D
        · by_cases h1Z : e.1 ∈ Z
          · left
            simp only [mix2, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
            exact Or.inr ⟨⟨(hD_iff e.1 h1D).1.mpr h1Z, (hD_iff e.1 h1D).2.mpr h1Z⟩, hD_notA e.1 h1D⟩
          · right
            have h21 : e.2 ∈ C1 := (hC1.1 e he).resolve_left (fun hm => h1Z ((hD_iff e.1 h1D).1.mp hm))
            have h22 : e.2 ∈ C2 := (hC2.1 e he).resolve_left (fun hm => h1Z ((hD_iff e.1 h1D).2.mp hm))
            by_cases h2A : e.2 ∈ A
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h21, h2A⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨h21, h22⟩, h2A⟩)
        · by_cases h2D : e.2 ∈ D
          · by_cases h2Z : e.2 ∈ Z
            · right
              simp only [mix2, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
              exact Or.inr ⟨⟨(hD_iff e.2 h2D).1.mpr h2Z, (hD_iff e.2 h2D).2.mpr h2Z⟩, hD_notA e.2 h2D⟩
            · left
              have h11 : e.1 ∈ C1 := (hC1.1 e he).resolve_right (fun hm => h2Z ((hD_iff e.2 h2D).1.mp hm))
              have h12 : e.1 ∈ C2 := (hC2.1 e he).resolve_right (fun hm => h2Z ((hD_iff e.2 h2D).2.mp hm))
              by_cases h1A : e.1 ∈ A
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h11, h1A⟩)
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨h11, h12⟩, h1A⟩)
          · have hb := hBip e he h1D h2D
            by_cases h1S : e.1 ∈ S
            · have h1A : e.1 ∈ A := Finset.mem_sdiff.mpr ⟨h1S, h1D⟩
              have h2nA : e.2 ∉ A := fun hm => (hb.mp h1S) (Finset.mem_sdiff.mp hm).1
              by_cases h21 : e.2 ∈ C1
              · by_cases h22 : e.2 ∈ C2
                · right; exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨h21, h22⟩, h2nA⟩)
                · left
                  exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ ((hC2.1 e he).resolve_right h22), h1A⟩)
              · left
                exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ((hC1.1 e he).resolve_right h21), h1A⟩)
            · have h1nA : e.1 ∉ A := fun hm => h1S (Finset.mem_sdiff.mp hm).1
              have h2S : e.2 ∈ S := by tauto
              have h2A : e.2 ∈ A := Finset.mem_sdiff.mpr ⟨h2S, h2D⟩
              by_cases h11 : e.1 ∈ C1
              · by_cases h12 : e.1 ∈ C2
                · left; exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨h11, h12⟩, h1nA⟩)
                · right
                  exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ ((hC2.1 e he).resolve_left h12), h2A⟩)
              · right
                exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ((hC1.1 e he).resolve_left h11), h2A⟩)
      have hsum_eq : (mix1 C1 C2).sum w + (mix2 C1 C2).sum w = C1.sum w + C2.sum w := by
        have hrew : ∀ X : Finset (Fin N), X.sum w =
            (Finset.univ : Finset (Fin N)).sum (fun u => if u ∈ X then w u else 0) := by
          intro X; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hrew, hrew, hrew, hrew, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _
        by_cases huA : u ∈ A <;> by_cases h1 : u ∈ C1 <;> by_cases h2 : u ∈ C2 <;>
          simp [mix1, mix2, huA, h1, h2]
      have hw1_le : C1.sum w ≤ (mix1 C1 C2).sum w := hC1.2.1 _ hcov1
      have hw2_le : C2.sum w ≤ (mix2 C1 C2).sum w := hC2.2.1 _ hcov2
      have hw12 : C1.sum w = C2.sum w := Nat.le_antisymm (hC1.2.1 _ hC2.1) (hC2.2.1 _ hC1.1)
      have hwm1 : (mix1 C1 C2).sum w = C1.sum w := by omega
      have hwm2 : (mix2 C1 C2).sum w = C1.sum w := by omega
      have hsub_inter1 : C1 ∩ C2 ⊆ mix1 C1 C2 := by
        intro u hu
        rcases Finset.mem_inter.mp hu with ⟨h1, h2⟩
        by_cases huA : u ∈ A
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h1, h2⟩, huA⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h1, huA⟩)
      have hsub_inter2 : C1 ∩ C2 ⊆ mix2 C1 C2 := by
        intro u hu
        rcases Finset.mem_inter.mp hu with ⟨h1, h2⟩
        by_cases huA : u ∈ A
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h1, huA⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨h1, h2⟩, huA⟩)
      have hsub_un1 : mix1 C1 C2 ⊆ C1 ∪ C2 := by
        intro u hu; simp only [mix1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hu ⊢; tauto
      have hsub_un2 : mix2 C1 C2 ⊆ C1 ∪ C2 := by
        intro u hu; simp only [mix2, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hu ⊢; tauto
      have hZ_m1 : mix1 C1 C2 ∩ D = Z := by
        ext u; simp only [Finset.mem_inter, mix1, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hm, huD⟩
          rcases hm with ⟨⟨h1, _⟩, _⟩ | ⟨h1 | h2, _⟩
          · exact (hD_iff u huD).1.mp h1
          · exact (hD_iff u huD).1.mp h1
          · exact (hD_iff u huD).2.mp h2
        · intro huZ; have huD : u ∈ D := hZD huZ
          exact ⟨Or.inr ⟨Or.inl ((hD_iff u huD).1.mpr huZ), hD_notA u huD⟩, huD⟩
      have hZ_m2 : mix2 C1 C2 ∩ D = Z := by
        ext u; simp only [Finset.mem_inter, mix2, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hm, huD⟩
          rcases hm with ⟨h1 | h2, _⟩ | ⟨⟨h1, _⟩, _⟩
          · exact (hD_iff u huD).1.mp h1
          · exact (hD_iff u huD).2.mp h2
          · exact (hD_iff u huD).1.mp h1
        · intro huZ; have huD : u ∈ D := hZD huZ
          exact ⟨Or.inr ⟨⟨(hD_iff u huD).1.mpr huZ, (hD_iff u huD).2.mpr huZ⟩, hD_notA u huD⟩, huD⟩
      refine ⟨⟨⟨hcov1, fun E hE => hwm1 ▸ hC1.2.1 E hE,
        Finset.Subset.trans (Finset.subset_inter hC1.2.2.1 hC2.2.2.1) hsub_inter1,
        Finset.disjoint_of_subset_right hsub_un1 (Finset.disjoint_union_right.mpr ⟨hC1.2.2.2, hC2.2.2.2⟩)⟩,
        hZ_m1⟩,
        ⟨⟨hcov2, fun E hE => hwm2 ▸ hC1.2.1 E hE,
        Finset.Subset.trans (Finset.subset_inter hC1.2.2.1 hC2.2.2.1) hsub_inter2,
        Finset.disjoint_of_subset_right hsub_un2 (Finset.disjoint_union_right.mpr ⟨hC1.2.2.2, hC2.2.2.2⟩)⟩,
        hZ_m2⟩⟩
    have hProj_ne : Proj.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    have hcover_ex : ∀ σ ∈ Proj, ∃ C : Finset (Fin N), sel C ∧ C ∩ D = Z ∧ ∀ i j, p (t, i, j) ∈ C ↔ σ i = j :=
      fun σ hσ => (mem_cfilter.mp hσ).2
    choose C_of hC_sel hC_Z hC_read using hcover_ex
    have hex_min : ∃ Cmin : Finset (Fin N), sel Cmin ∧ Cmin ∩ D = Z ∧
        ∀ σ (hσ : σ ∈ Proj),
          (∀ i : Fin n, (i, σ i) ∉ P → p (t, i, σ i) ∈ Cmin) ∧
          (∀ i j : Fin n, (i, j) ∈ P → p (t, i, j) ∈ Cmin → σ i = j) := by
      have hfold : ∀ T : Finset (Equiv.Perm (Fin n)), T.Nonempty → T ⊆ Proj →
          ∃ C : Finset (Fin N), sel C ∧ C ∩ D = Z ∧
            ∀ σ ∈ T,
              (∀ i : Fin n, (i, σ i) ∉ P → p (t, i, σ i) ∈ C) ∧
              (∀ i j : Fin n, (i, j) ∈ P → p (t, i, j) ∈ C → σ i = j) := by
        intro T
        induction T using Finset.induction with
        | empty => intro hne; exact False.elim (Finset.not_nonempty_empty hne)
        | insert σ0 T' _ ih =>
          intro _ hsub
          have hσ0 : σ0 ∈ Proj := hsub (Finset.mem_insert_self σ0 T')
          by_cases hT' : T' = ∅
          · subst hT'
            refine ⟨C_of σ0 hσ0, hC_sel σ0 hσ0, hC_Z σ0 hσ0, ?_⟩
            intro σ hσ; have heq := Finset.mem_singleton.mp hσ; subst heq
            exact ⟨fun i _ => (hC_read σ hσ0 i (σ i)).mpr rfl, fun i j _ hm => (hC_read σ hσ0 i j).mp hm⟩
          · obtain ⟨C', hC'sel, hC'Z, hC'prop⟩ :=
              ih (Finset.nonempty_iff_ne_empty.mpr hT') (Finset.Subset.trans (Finset.subset_insert σ0 T') hsub)
            have hm := (hmix_closed (C_of σ0 hσ0) C' (hC_sel σ0 hσ0) (hC_Z σ0 hσ0) hC'sel hC'Z).1
            refine ⟨mix1 (C_of σ0 hσ0) C', hm.1, hm.2, ?_⟩
            intro σ hσ
            rcases Finset.mem_insert.mp hσ with rfl | hσ'
            · constructor
              · intro i hnP
                have hnotA : p (t, i, σ i) ∉ A := fun hmem => hnP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
                exact Finset.mem_union_right _
                  (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ((hC_read σ hσ0 i (σ i)).mpr rfl), hnotA⟩)
              · intro i j hP hmem
                have hA : p (t, i, j) ∈ A := (Finset.mem_filter.mp hP).2
                rcases Finset.mem_union.mp hmem with hL | hR
                · exact (hC_read σ hσ0 i j).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hL).1).1
                · exact False.elim ((Finset.mem_sdiff.mp hR).2 hA)
            · constructor
              · intro i hnP
                have hnotA : p (t, i, σ i) ∉ A := fun hmem => hnP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
                exact Finset.mem_union_right _
                  (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ((hC'prop σ hσ').1 i hnP), hnotA⟩)
              · intro i j hP hmem
                have hA : p (t, i, j) ∈ A := (Finset.mem_filter.mp hP).2
                rcases Finset.mem_union.mp hmem with hL | hR
                · exact (hC'prop σ hσ').2 i j hP (Finset.mem_inter.mp (Finset.mem_inter.mp hL).1).2
                · exact False.elim ((Finset.mem_sdiff.mp hR).2 hA)
      obtain ⟨Cmin, h1, h2, h3⟩ := hfold Proj hProj_ne (Finset.Subset.refl _)
      exact ⟨Cmin, h1, h2, fun σ hσ => h3 σ hσ⟩
    have hex_max : ∃ Cmax : Finset (Fin N), sel Cmax ∧ Cmax ∩ D = Z ∧
        ∀ σ (hσ : σ ∈ Proj),
          (∀ i : Fin n, (i, σ i) ∈ P → p (t, i, σ i) ∈ Cmax) ∧
          (∀ i j : Fin n, (i, j) ∉ P → p (t, i, j) ∈ Cmax → σ i = j) := by
      have hfold : ∀ T : Finset (Equiv.Perm (Fin n)), T.Nonempty → T ⊆ Proj →
          ∃ C : Finset (Fin N), sel C ∧ C ∩ D = Z ∧
            ∀ σ ∈ T,
              (∀ i : Fin n, (i, σ i) ∈ P → p (t, i, σ i) ∈ C) ∧
              (∀ i j : Fin n, (i, j) ∉ P → p (t, i, j) ∈ C → σ i = j) := by
        intro T
        induction T using Finset.induction with
        | empty => intro hne; exact False.elim (Finset.not_nonempty_empty hne)
        | insert σ0 T' _ ih =>
          intro _ hsub
          have hσ0 : σ0 ∈ Proj := hsub (Finset.mem_insert_self σ0 T')
          by_cases hT' : T' = ∅
          · subst hT'
            refine ⟨C_of σ0 hσ0, hC_sel σ0 hσ0, hC_Z σ0 hσ0, ?_⟩
            intro σ hσ; have heq := Finset.mem_singleton.mp hσ; subst heq
            exact ⟨fun i _ => (hC_read σ hσ0 i (σ i)).mpr rfl, fun i j _ hm => (hC_read σ hσ0 i j).mp hm⟩
          · obtain ⟨C', hC'sel, hC'Z, hC'prop⟩ :=
              ih (Finset.nonempty_iff_ne_empty.mpr hT') (Finset.Subset.trans (Finset.subset_insert σ0 T') hsub)
            have hm := (hmix_closed (C_of σ0 hσ0) C' (hC_sel σ0 hσ0) (hC_Z σ0 hσ0) hC'sel hC'Z).2
            refine ⟨mix2 (C_of σ0 hσ0) C', hm.1, hm.2, ?_⟩
            intro σ hσ
            rcases Finset.mem_insert.mp hσ with rfl | hσ'
            · constructor
              · intro i hP
                have hA : p (t, i, σ i) ∈ A := (Finset.mem_filter.mp hP).2
                exact Finset.mem_union_left _
                  (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ((hC_read σ hσ0 i (σ i)).mpr rfl), hA⟩)
              · intro i j hnP hmem
                have hnotA : p (t, i, j) ∉ A := fun hm => hnP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
                rcases Finset.mem_union.mp hmem with hL | hR
                · exact False.elim (hnotA (Finset.mem_inter.mp hL).2)
                · exact (hC_read σ hσ0 i j).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hR).1).1
            · constructor
              · intro i hP
                have hA : p (t, i, σ i) ∈ A := (Finset.mem_filter.mp hP).2
                exact Finset.mem_union_left _
                  (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ ((hC'prop σ hσ').1 i hP), hA⟩)
              · intro i j hnP hmem
                have hnotA : p (t, i, j) ∉ A := fun hm => hnP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
                rcases Finset.mem_union.mp hmem with hL | hR
                · exact False.elim (hnotA (Finset.mem_inter.mp hL).2)
                · exact (hC'prop σ hσ').2 i j hnP (Finset.mem_inter.mp (Finset.mem_sdiff.mp hR).1).2
      obtain ⟨Cmax, h1, h2, h3⟩ := hfold Proj hProj_ne (Finset.Subset.refl _)
      exact ⟨Cmax, h1, h2, fun σ hσ => h3 σ hσ⟩
    obtain ⟨Cmin, hCmin_sel, hCmin_Z, hCmin_prop⟩ := hex_min
    obtain ⟨Cmax, hCmax_sel, hCmax_Z, hCmax_prop⟩ := hex_max
    obtain ⟨τmin, hτmin_read⟩ := hSound Cmin hCmin_sel
    obtain ⟨τmax, hτmax_read⟩ := hSound Cmax hCmax_sel
    set σmin := τmin t
    set σmax := τmax t
    have hσmin_read : ∀ i j, p (t, i, j) ∈ Cmin ↔ σmin i = j := hτmin_read t
    have hσmax_read : ∀ i j, p (t, i, j) ∈ Cmax ↔ σmax i = j := hτmax_read t
    have hσmin_mem : σmin ∈ Proj :=
      mem_cfilter.mpr ⟨Finset.mem_univ _, Cmin, hCmin_sel, hCmin_Z, hσmin_read⟩
    have hσmax_mem : σmax ∈ Proj :=
      mem_cfilter.mpr ⟨Finset.mem_univ _, Cmax, hCmax_sel, hCmax_Z, hσmax_read⟩
    have hchoice : ∀ σ ∈ Proj, ∀ i : Fin n, σ i = σmin i ∨ σ i = σmax i := by
      intro σ hσ i
      by_cases hP : (i, σ i) ∈ P
      · right; exact ((hσmax_read i (σ i)).mp ((hCmax_prop σ hσ).1 i hP)).symm
      · left; exact ((hσmin_read i (σ i)).mp ((hCmin_prop σ hσ).1 i hP)).symm
    have hmax_in_P : ∀ i : Fin n, σmin i ≠ σmax i → (i, σmax i) ∈ P := by
      intro i hne; by_contra hnP
      exact hne ((hCmax_prop σmin hσmin_mem).2 i (σmax i) hnP ((hσmax_read i (σmax i)).mpr rfl))
    have hmin_not_P : ∀ i : Fin n, σmin i ≠ σmax i → (i, σmin i) ∉ P := by
      intro i hne hP
      exact hne ((hCmin_prop σmax hσmax_mem).2 i (σmin i) hP ((hσmin_read i (σmin i)).mpr rfl)).symm
    set π : Equiv.Perm (Fin n) := σmin⁻¹ * σmax
    set Move := (Finset.univ : Finset (Fin n)).filter (fun x => π x ≠ x)
    set Orbs := Move.image (orbitOf π)
    have hmove_iff : ∀ x : Fin n, x ∈ Move ↔ σmin x ≠ σmax x := by
      intro x; dsimp only [Move]; rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, π, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
      constructor
      · intro hne heq; apply hne; rw [← heq]; simp
      · intro hne heq; apply hne; have := congrArg σmin heq; simpa using this.symm
    have h2c : 2 * Orbs.card ≤ Move.card := two_mul_orbits_le_move π
    have hc_le : Orbs.card ≤ n / 2 := by
      have hM : Move.card ≤ n := by simpa using Finset.card_le_univ Move
      omega
    have horb_const : ∀ σ ∈ Proj, ∀ x y : Fin n,
        y ∈ orbitOf π x → (σ x = σmax x ↔ σ y = σmax y) := by
      have hstep : ∀ σ ∈ Proj, ∀ z : Fin n, σ z = σmax z → σ (π z) = σmax (π z) := by
        intro σ hσ z hz
        by_cases hfix : π z = z
        · rw [hfix]; exact hz
        · have hmin_eq : σmin (π z) = σmax z := by simp [π, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
          have hne : σ (π z) ≠ σmin (π z) := by
            rw [hmin_eq, ← hz]; intro heq; exact hfix (σ.injective heq)
          exact (hchoice σ hσ (π z)).resolve_left hne
      have hpow_step : ∀ σ ∈ Proj, ∀ k : Nat, ∀ x : Fin n,
          σ x = σmax x → σ ((π ^ k) x) = σmax ((π ^ k) x) := by
        intro σ hσ k
        induction k with
        | zero => intro x hx; simpa using hx
        | succ k ih =>
          intro x hx; rw [pow_succ', Equiv.Perm.mul_apply]
          exact hstep σ hσ ((π ^ k) x) (ih x hx)
      intro σ hσ x y hy
      constructor
      · intro hx
        simp only [orbitOf, Finset.mem_image, Finset.mem_range] at hy
        rcases hy with ⟨k, _, rfl⟩
        exact hpow_step σ hσ k x hx
      · intro hy_eq
        have hx : x ∈ orbitOf π y := (orbit_eq_of_mem π hy).symm ▸ mem_orbit_self π x
        simp only [orbitOf, Finset.mem_image, Finset.mem_range] at hx
        rcases hx with ⟨k, _, rfl⟩
        exact hpow_step σ hσ k y hy_eq
    let tag : Equiv.Perm (Fin n) → Finset (Finset (Fin n)) :=
      fun σ => Orbs.filter (fun O => ∀ x ∈ O, σ x = σmax x)
    have htag_inj : Set.InjOn tag (Proj : Set (Equiv.Perm (Fin n))) := by
      intro σ1 hσ1 σ2 hσ2 heq
      simp only [Finset.mem_coe] at hσ1 hσ2
      dsimp only [tag] at heq
      apply Equiv.ext; intro x
      by_cases hxm : x ∈ Move
      · have hO : orbitOf π x ∈ Orbs := Finset.mem_image.mpr ⟨x, hxm, rfl⟩
        have hiff : orbitOf π x ∈ Orbs.filter (fun O => ∀ z ∈ O, σ1 z = σmax z) ↔
            orbitOf π x ∈ Orbs.filter (fun O => ∀ z ∈ O, σ2 z = σmax z) := by rw [heq]
        simp only [Finset.mem_filter, hO, true_and] at hiff
        by_cases h1 : σ1 x = σmax x
        · have hall1 : ∀ z ∈ orbitOf π x, σ1 z = σmax z := fun z hz => (horb_const σ1 hσ1 x z hz).mp h1
          exact h1.trans (hiff.mp hall1 x (mem_orbit_self π x)).symm
        · have h2 : σ2 x ≠ σmax x := fun h2eq =>
            h1 (hiff.mpr (fun z hz => (horb_const σ2 hσ2 x z hz).mp h2eq) x (mem_orbit_self π x))
          exact ((hchoice σ1 hσ1 x).resolve_right h1).trans ((hchoice σ2 hσ2 x).resolve_right h2).symm
      · have hfix : σmin x = σmax x := by by_contra hne; exact hxm ((hmove_iff x).mpr hne)
        have e1 : σ1 x = σmax x := (hchoice σ1 hσ1 x).elim (fun e => e.trans hfix) id
        have e2 : σ2 x = σmax x := (hchoice σ2 hσ2 x).elim (fun e => e.trans hfix) id
        exact e1.trans e2.symm
    have hhits_eq : ∀ σ ∈ Proj,
        (Finset.univ.filter (fun i : Fin n => (i, σ i) ∈ P)).card =
          (Finset.univ.filter (fun i : Fin n => i ∉ Move ∧ (i, σmax i) ∈ P)).card +
          (tag σ).sum Finset.card := by
      intro σ hσ
      set Ffix := (Finset.univ : Finset (Fin n)).filter (fun i => i ∉ Move ∧ (i, σmax i) ∈ P)
      set Fmov := (tag σ).biUnion id
      have hdisj_orbs : Set.PairwiseDisjoint ((tag σ) : Set (Finset (Fin n))) id := by
        intro O1 hO1 O2 hO2 hne
        simp only [Finset.mem_coe, tag, Orbs, Finset.mem_filter, Finset.mem_image] at hO1 hO2
        rcases hO1.1 with ⟨x1, _, rfl⟩
        rcases hO2.1 with ⟨x2, _, rfl⟩
        exact orbit_disjoint_of_ne π hne
      have hdisj_fm : Disjoint Ffix Fmov := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Ffix, Finset.mem_filter, Finset.mem_univ, true_and] at hi1
        simp only [Fmov, Finset.mem_biUnion, tag, Orbs, Finset.mem_filter, Finset.mem_image, id_eq] at hi2
        rcases hi2 with ⟨O, ⟨⟨x, hxm, rfl⟩, _⟩, hiO⟩
        apply hi1.1
        have heq := orbit_eq_of_mem π hiO
        have hxO : x ∈ orbitOf π i := heq.symm ▸ mem_orbit_self π x
        simp only [orbitOf, Finset.mem_image, Finset.mem_range] at hxO
        rcases hxO with ⟨k, _, rfl⟩
        dsimp only [Move] at hxm ⊢
        rw [Finset.mem_filter] at hxm ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        intro hfix
        apply hxm.2
        have : (π ^ k) (π i) = (π ^ k) i := by rw [hfix]
        rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply] at this
        exact this
      have hun : (Finset.univ : Finset (Fin n)).filter (fun i => (i, σ i) ∈ P) = Ffix ∪ Fmov := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Ffix, Fmov,
          Finset.mem_biUnion, tag, Orbs, Finset.mem_image, id_eq]
        by_cases him : i ∈ Move
        · constructor
          · intro hP
            right
            have hne := (hmove_iff i).mp him
            have hσmax_i : σ i = σmax i := by
              rcases hchoice σ hσ i with hmin | hmax
              · exact False.elim (hmin_not_P i hne (hmin ▸ hP))
              · exact hmax
            refine ⟨orbitOf π i, ⟨⟨i, him, rfl⟩, fun z hz => (horb_const σ hσ i z hz).mp hσmax_i⟩,
              mem_orbit_self π i⟩
          · rintro (⟨hnm, _⟩ | ⟨O, ⟨⟨x, _, rfl⟩, hall⟩, hiO⟩)
            · exact False.elim (hnm him)
            · rw [hall i hiO]
              exact hmax_in_P i ((hmove_iff i).mp him)
        · have hfix : σmin i = σmax i := by by_contra hne; exact him ((hmove_iff i).mpr hne)
          have hσeq : σ i = σmax i := (hchoice σ hσ i).elim (fun e => e.trans hfix) id
          constructor
          · intro hP; left; exact ⟨him, hσeq ▸ hP⟩
          · rintro (⟨_, hP⟩ | ⟨O, ⟨⟨x, hxm, rfl⟩, _⟩, hiO⟩)
            · exact hσeq.symm ▸ hP
            · exfalso
              have hmem : i ∈ Fmov := Finset.mem_biUnion.mpr
                ⟨orbitOf π x, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hxm, rfl⟩,
                  fun z hz => by exfalso; exact him (by
                    have heq := orbit_eq_of_mem π hiO
                    have hxO : x ∈ orbitOf π i := heq.symm ▸ mem_orbit_self π x
                    simp only [orbitOf, Finset.mem_image, Finset.mem_range] at hxO
                    rcases hxO with ⟨k, _, rfl⟩
                    dsimp only [Move] at hxm ⊢; rw [Finset.mem_filter] at hxm ⊢
                    refine ⟨Finset.mem_univ _, fun hf => hxm.2 ?_⟩
                    have h1 : (π ^ k) (π i) = (π ^ k) i := by rw [hf]
                    rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply] at h1
                    exact h1)⟩, hiO⟩
              exact him (by
                have heq := orbit_eq_of_mem π hiO
                have hxO : x ∈ orbitOf π i := heq.symm ▸ mem_orbit_self π x
                simp only [orbitOf, Finset.mem_image, Finset.mem_range] at hxO
                rcases hxO with ⟨k, _, rfl⟩
                dsimp only [Move] at hxm ⊢; rw [Finset.mem_filter] at hxm ⊢
                refine ⟨Finset.mem_univ _, fun hf => hxm.2 ?_⟩
                have h1 : (π ^ k) (π i) = (π ^ k) i := by rw [hf]
                rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply] at h1
                exact h1)
      rw [hun, Finset.card_union_of_disjoint hdisj_fm, Finset.card_biUnion hdisj_orbs]
      rfl
    set Sub := Proj.filter (fun σ =>
      let hits := (Finset.univ.filter (fun i : Fin n => (i, σ i) ∈ P)).card
      hits = h ∨ hits = h + 1)
    set 𝒜 := Sub.image tag
    have hcard_eq : Sub.card = 𝒜.card := by
      symm
      apply Finset.card_image_of_injOn
      intro σ1 h1 σ2 h2 heq
      exact htag_inj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 heq
    have h𝒜_sub : ∀ X ∈ 𝒜, X ⊆ Orbs := by
      intro X hX
      simp only [𝒜, Finset.mem_image] at hX
      rcases hX with ⟨σ, _, rfl⟩
      exact Finset.filter_subset _ _
    have h𝒜_anti : ∀ X ∈ 𝒜, ∀ Y ∈ 𝒜, X ⊆ Y → X = Y := by
      intro X hX Y hY hXY
      simp only [𝒜, Sub, Finset.mem_image, Finset.mem_filter] at hX hY
      rcases hX with ⟨σ1, ⟨hσ1, hh1⟩, rfl⟩
      rcases hY with ⟨σ2, ⟨hσ2, hh2⟩, rfl⟩
      by_contra hne
      have hss : tag σ1 ⊂ tag σ2 := Finset.ssubset_iff_subset_ne.mpr ⟨hXY, hne⟩
      obtain ⟨O0, hO0_2, hO0_1⟩ := Finset.exists_of_ssubset hss
      have hO0_orb : O0 ∈ Orbs := (Finset.mem_filter.mp hO0_2).1
      have hO0_card : 2 ≤ O0.card := by
        simp only [Orbs, Move, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hO0_orb
        rcases hO0_orb with ⟨x, hne_x, rfl⟩
        have hsub : ({x, π x} : Finset (Fin n)) ⊆ orbitOf π x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_orbit_self π z
          · simpa using pow_mem_orbit π x 1
        rw [← Finset.card_pair (Ne.symm hne_x)]
        exact Finset.card_le_card hsub
      have hsum_ge : (tag σ1).sum Finset.card + 2 ≤ (tag σ2).sum Finset.card := by
        have h1 : (tag σ2).sum Finset.card =
            (tag σ1).sum Finset.card + (tag σ2 \ tag σ1).sum Finset.card := by
          rw [← Finset.sum_sdiff hXY, Nat.add_comm]
        have h2 : O0.card ≤ (tag σ2 \ tag σ1).sum Finset.card :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨hO0_2, hO0_1⟩)
        omega
      have he1 := hhits_eq σ1 hσ1
      have he2 := hhits_eq σ2 hσ2
      omega
    rw [hcard_eq]
    exact Nat.le_trans (sperner_bound Orbs 𝒜 h𝒜_sub h𝒜_anti) (choose_half_mono_le hc_le)

def splitPerm {k n : Nat} (hk : k ≤ n)
    (a : Equiv.Perm (Fin k)) (b : Equiv.Perm (Fin (n - k))) : Equiv.Perm (Fin n) :=
  { toFun := fun i =>
      if hi : i.val < k then ⟨(a ⟨i.val, hi⟩).val, by omega⟩
      else ⟨k + (b ⟨i.val - k, by omega⟩).val, by omega⟩
    invFun := fun i =>
      if hi : i.val < k then ⟨(a.symm ⟨i.val, hi⟩).val, by omega⟩
      else ⟨k + (b.symm ⟨i.val - k, by omega⟩).val, by omega⟩
    left_inv := fun i => by
      apply Fin.ext
      by_cases hi : i.val < k
      · have h1 : (a ⟨i.val, hi⟩).val < k := (a ⟨i.val, hi⟩).isLt
        simp only [dif_pos hi, dif_pos h1]
        exact congrArg Fin.val (a.symm_apply_apply ⟨i.val, hi⟩)
      · have h1 : ¬ k + (b ⟨i.val - k, by omega⟩).val < k := by omega
        have hblt := (b ⟨i.val - k, by omega⟩).isLt
        simp only [dif_neg hi, dif_neg h1]
        have hsub : (⟨k + (b ⟨i.val - k, by omega⟩).val - k, by omega⟩ : Fin (n - k)) =
            b ⟨i.val - k, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hsub, b.symm_apply_apply]; dsimp only; omega
    right_inv := fun i => by
      apply Fin.ext
      by_cases hi : i.val < k
      · have h1 : (a.symm ⟨i.val, hi⟩).val < k := (a.symm ⟨i.val, hi⟩).isLt
        simp only [dif_pos hi, dif_pos h1]
        exact congrArg Fin.val (a.apply_symm_apply ⟨i.val, hi⟩)
      · have h1 : ¬ k + (b.symm ⟨i.val - k, by omega⟩).val < k := by omega
        have hblt := (b.symm ⟨i.val - k, by omega⟩).isLt
        simp only [dif_neg hi, dif_neg h1]
        have hsub : (⟨k + (b.symm ⟨i.val - k, by omega⟩).val - k, by omega⟩ : Fin (n - k)) =
            b.symm ⟨i.val - k, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hsub, b.apply_symm_apply]; dsimp only; omega }

lemma splitPerm_lt_iff {k n : Nat} (hk : k ≤ n)
    (a : Equiv.Perm (Fin k)) (b : Equiv.Perm (Fin (n - k))) (i : Fin n) :
    (splitPerm hk a b i).val < k ↔ i.val < k := by
  by_cases hi : i.val < k
  · simp [splitPerm, dif_pos hi, (a ⟨i.val, hi⟩).isLt, hi]
  · simp only [splitPerm, Equiv.coe_fn_mk, dif_neg hi]; omega

lemma splitPerm_mul {k n : Nat} (hk : k ≤ n)
    (a1 a2 : Equiv.Perm (Fin k)) (b1 b2 : Equiv.Perm (Fin (n - k))) :
    splitPerm hk (a1 * a2) (b1 * b2) = splitPerm hk a1 b1 * splitPerm hk a2 b2 := by
  ext i
  simp only [Equiv.Perm.mul_apply]
  by_cases hi : i.val < k
  · have h2 : (a2 ⟨i.val, hi⟩).val < k := (a2 ⟨i.val, hi⟩).isLt
    simp only [splitPerm, Equiv.coe_fn_mk, dif_pos hi, dif_pos h2, Equiv.Perm.mul_apply]
  · have h2 : ¬ k + (b2 ⟨i.val - k, by omega⟩).val < k := by omega
    have hblt := (b2 ⟨i.val - k, by omega⟩).isLt
    simp only [splitPerm, Equiv.coe_fn_mk, dif_neg hi, dif_neg h2, Equiv.Perm.mul_apply]
    congr 2
    have hsub : (⟨k + (b2 ⟨i.val - k, by omega⟩).val - k, by omega⟩ : Fin (n - k)) =
        b2 ⟨i.val - k, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hsub]

lemma splitPerm_surj {k n : Nat} (hk : k ≤ n) (ρ : Equiv.Perm (Fin n))
    (hpres : ∀ i : Fin n, (ρ i).val < k ↔ i.val < k) :
    ∃ (a : Equiv.Perm (Fin k)) (b : Equiv.Perm (Fin (n - k))), splitPerm hk a b = ρ := by
  have hpres_symm : ∀ j : Fin n, (ρ.symm j).val < k ↔ j.val < k :=
    fun j => by simpa using (hpres (ρ.symm j)).symm
  let a : Equiv.Perm (Fin k) :=
    { toFun := fun x => ⟨(ρ ⟨x.val, by omega⟩).val, (hpres ⟨x.val, by omega⟩).mpr x.isLt⟩
      invFun := fun x => ⟨(ρ.symm ⟨x.val, by omega⟩).val, (hpres_symm ⟨x.val, by omega⟩).mpr x.isLt⟩
      left_inv := fun x => by
        apply Fin.ext; dsimp only
        exact congrArg (Fin.val : Fin n → Nat) (ρ.symm_apply_apply ⟨x.val, by omega⟩)
      right_inv := fun x => by
        apply Fin.ext; dsimp only
        exact congrArg (Fin.val : Fin n → Nat) (ρ.apply_symm_apply ⟨x.val, by omega⟩) }
  let b : Equiv.Perm (Fin (n - k)) :=
    { toFun := fun x => ⟨(ρ ⟨k + x.val, by omega⟩).val - k, by
        have hlt := (ρ ⟨k + x.val, by omega⟩).isLt
        have hge : ¬ (ρ ⟨k + x.val, by omega⟩).val < k := by rw [hpres]; dsimp only; omega
        omega⟩
      invFun := fun x => ⟨(ρ.symm ⟨k + x.val, by omega⟩).val - k, by
        have hlt := (ρ.symm ⟨k + x.val, by omega⟩).isLt
        have hge : ¬ (ρ.symm ⟨k + x.val, by omega⟩).val < k := by rw [hpres_symm]; dsimp only; omega
        omega⟩
      left_inv := fun x => by
        apply Fin.ext
        have hge : ¬ (ρ ⟨k + x.val, by omega⟩).val < k := by rw [hpres]; dsimp only; omega
        have hlt := (ρ ⟨k + x.val, by omega⟩).isLt
        have heq : (⟨k + ((ρ ⟨k + x.val, by omega⟩).val - k), by omega⟩ : Fin n) =
            ρ ⟨k + x.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        dsimp only; rw [heq, ρ.symm_apply_apply]; dsimp only; omega
      right_inv := fun x => by
        apply Fin.ext
        have hge : ¬ (ρ.symm ⟨k + x.val, by omega⟩).val < k := by rw [hpres_symm]; dsimp only; omega
        have hlt := (ρ.symm ⟨k + x.val, by omega⟩).isLt
        have heq : (⟨k + ((ρ.symm ⟨k + x.val, by omega⟩).val - k), by omega⟩ : Fin n) =
            ρ.symm ⟨k + x.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        dsimp only; rw [heq, ρ.apply_symm_apply]; dsimp only; omega }
  refine ⟨a, b, ?_⟩
  apply Equiv.ext; intro i; apply Fin.ext
  by_cases hi : i.val < k
  · simp [splitPerm, dif_pos hi, a]
  · simp only [splitPerm, Equiv.coe_fn_mk, dif_neg hi, b]
    have hge : ¬ (ρ i).val < k := by rw [hpres]; exact hi
    have heqi : (⟨k + (i.val - k), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
    rw [heqi]; omega

abbrev BalGrp (n : Nat) :=
  Equiv.Perm (Fin (n / 2)) × Equiv.Perm (Fin (n - n / 2)) ×
  Equiv.Perm (Fin (n / 2)) × Equiv.Perm (Fin (n - n / 2))

def balRow {n : Nat} (g : BalGrp n) : Equiv.Perm (Fin n) :=
  splitPerm (Nat.div_le_self n 2) g.1 g.2.1

def balCol {n : Nat} (g : BalGrp n) : Equiv.Perm (Fin n) :=
  splitPerm (Nat.div_le_self n 2) g.2.2.1 g.2.2.2

def balCubePerm {n : Nat} (S : Finset (Fin (n / 2))) : Equiv.Perm (Fin n) :=
  let q := n / 2
  { toFun := fun i =>
      if h1 : i.val < q then
        if (⟨i.val, h1⟩ : Fin q) ∈ S then ⟨q + i.val, by omega⟩ else i
      else if h2 : i.val < 2 * q then
        if (⟨i.val - q, by omega⟩ : Fin q) ∈ S then ⟨i.val - q, by omega⟩ else i
      else i
    invFun := fun i =>
      if h1 : i.val < q then
        if (⟨i.val, h1⟩ : Fin q) ∈ S then ⟨q + i.val, by omega⟩ else i
      else if h2 : i.val < 2 * q then
        if (⟨i.val - q, by omega⟩ : Fin q) ∈ S then ⟨i.val - q, by omega⟩ else i
      else i
    left_inv := fun i => by
      apply Fin.ext
      by_cases h1 : i.val < q
      · by_cases hS : (⟨i.val, h1⟩ : Fin q) ∈ S
        · have ha : ¬ q + i.val < q := by omega
          have hb : q + i.val < 2 * q := by omega
          have hS' : (⟨q + i.val - q, by omega⟩ : Fin q) ∈ S := by
            convert hS using 1; exact Fin.ext (by dsimp only; omega)
          simp only [dif_pos h1, if_pos hS, dif_neg ha, dif_pos hb, if_pos hS']; omega
        · simp [dif_pos h1, if_neg hS]
      · by_cases h2 : i.val < 2 * q
        · by_cases hS : (⟨i.val - q, by omega⟩ : Fin q) ∈ S
          · have ha : i.val - q < q := by omega
            simp only [dif_neg h1, dif_pos h2, if_pos hS, dif_pos ha, if_pos hS]; omega
          · simp [dif_neg h1, dif_pos h2, if_neg hS]
        · simp [dif_neg h1, dif_neg h2]
    right_inv := fun i => by
      apply Fin.ext
      by_cases h1 : i.val < q
      · by_cases hS : (⟨i.val, h1⟩ : Fin q) ∈ S
        · have ha : ¬ q + i.val < q := by omega
          have hb : q + i.val < 2 * q := by omega
          have hS' : (⟨q + i.val - q, by omega⟩ : Fin q) ∈ S := by
            convert hS using 1; exact Fin.ext (by dsimp only; omega)
          simp only [dif_pos h1, if_pos hS, dif_neg ha, dif_pos hb, if_pos hS']; omega
        · simp [dif_pos h1, if_neg hS]
      · by_cases h2 : i.val < 2 * q
        · by_cases hS : (⟨i.val - q, by omega⟩ : Fin q) ∈ S
          · have ha : i.val - q < q := by omega
            simp only [dif_neg h1, dif_pos h2, if_pos hS, dif_pos ha, if_pos hS]; omega
          · simp [dif_neg h1, dif_pos h2, if_neg hS]
        · simp [dif_neg h1, dif_neg h2] }

lemma balCubePerm_lt {n : Nat} (S : Finset (Fin (n / 2))) (s : Fin (n / 2)) :
    balCubePerm S ⟨s.val, by omega⟩ =
      if s ∈ S then ⟨n / 2 + s.val, by omega⟩ else ⟨s.val, by omega⟩ := by
  apply Fin.ext
  have hlt : s.val < n / 2 := s.isLt
  have heq : (⟨s.val, hlt⟩ : Fin (n / 2)) = s := Fin.ext rfl
  change (if h1 : s.val < n / 2 then
    if (⟨s.val, h1⟩ : Fin (n / 2)) ∈ S then ⟨n / 2 + s.val, by omega⟩ else ⟨s.val, by omega⟩
    else if h2 : s.val < 2 * (n / 2) then
      if (⟨s.val - n / 2, by omega⟩ : Fin (n / 2)) ∈ S then ⟨s.val - n / 2, by omega⟩ else ⟨s.val, by omega⟩
    else ⟨s.val, by omega⟩ : Fin n).val = _
  simp only [dif_pos hlt, heq]

lemma balCubePerm_mid {n : Nat} (S : Finset (Fin (n / 2))) (s : Fin (n / 2)) :
    balCubePerm S ⟨n / 2 + s.val, by omega⟩ =
      if s ∈ S then ⟨s.val, by omega⟩ else ⟨n / 2 + s.val, by omega⟩ := by
  apply Fin.ext
  have h1 : ¬ n / 2 + s.val < n / 2 := by omega
  have h2 : n / 2 + s.val < 2 * (n / 2) := by omega
  have heq : (⟨n / 2 + s.val - n / 2, by omega⟩ : Fin (n / 2)) = s := Fin.ext (by dsimp only; omega)
  change (if h1' : n / 2 + s.val < n / 2 then
    if (⟨n / 2 + s.val, h1'⟩ : Fin (n / 2)) ∈ S then ⟨n / 2 + (n / 2 + s.val), by omega⟩ else ⟨n / 2 + s.val, by omega⟩
    else if h2' : n / 2 + s.val < 2 * (n / 2) then
      if (⟨n / 2 + s.val - n / 2, by omega⟩ : Fin (n / 2)) ∈ S then ⟨n / 2 + s.val - n / 2, by omega⟩ else ⟨n / 2 + s.val, by omega⟩
    else ⟨n / 2 + s.val, by omega⟩ : Fin n).val = _
  simp only [dif_neg h1, dif_pos h2, heq]
  by_cases hs : s ∈ S
  · simp only [if_pos hs]; omega
  · simp only [if_neg hs]

lemma balCubePerm_last {n : Nat} (S : Finset (Fin (n / 2))) (hodd : n % 2 = 1) :
    balCubePerm S ⟨2 * (n / 2), by omega⟩ = ⟨2 * (n / 2), by omega⟩ := by
  apply Fin.ext
  have h1 : ¬ 2 * (n / 2) < n / 2 := by omega
  have h2 : ¬ 2 * (n / 2) < 2 * (n / 2) := lt_irrefl _
  change (if h1' : 2 * (n / 2) < n / 2 then
    if (⟨2 * (n / 2), h1'⟩ : Fin (n / 2)) ∈ S then ⟨n / 2 + 2 * (n / 2), by omega⟩ else ⟨2 * (n / 2), by omega⟩
    else if h2' : 2 * (n / 2) < 2 * (n / 2) then
      if (⟨2 * (n / 2) - n / 2, by omega⟩ : Fin (n / 2)) ∈ S then ⟨2 * (n / 2) - n / 2, by omega⟩ else ⟨2 * (n / 2), by omega⟩
    else ⟨2 * (n / 2), by omega⟩ : Fin n).val = _
  simp only [dif_neg h1, dif_neg h2]

def balAct {n : Nat} (g : BalGrp n) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  balCol g * σ * (balRow g)⁻¹

def balCubeSet {n : Nat} (g : BalGrp n) : Finset (Equiv.Perm (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin (n / 2)))).image (fun S => balAct g (balCubePerm S))

lemma perm_mapping_subset {α : Type*} [Fintype α] [DecidableEq α]
    (S T : Finset α) (h : S.card = T.card) :
    ∃ e : Equiv.Perm α, ∀ x : α, e x ∈ T ↔ x ∈ S := by
  have h1 : Fintype.card {x : α // x ∈ S} = Fintype.card {x : α // x ∈ T} := by
    rw [Fintype.card_coe, Fintype.card_coe, h]
  have h2 : Fintype.card {x : α // x ∉ S} = Fintype.card {x : α // x ∉ T} := by
    have hS : S.card + (Finset.univ.filter (fun x : α => x ∉ S)).card = Fintype.card α := by
      have hd : Disjoint S (Finset.univ.filter (fun x : α => x ∉ S)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_filter.mp hx2).2 hx1
      have hu : S ∪ Finset.univ.filter (fun x : α => x ∉ S) = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ]
    have hT : T.card + (Finset.univ.filter (fun x : α => x ∉ T)).card = Fintype.card α := by
      have hd : Disjoint T (Finset.univ.filter (fun x : α => x ∉ T)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_filter.mp hx2).2 hx1
      have hu : T ∪ Finset.univ.filter (fun x : α => x ∉ T) = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ]
    rw [Fintype.card_subtype, Fintype.card_subtype]
    omega
  let f1 := Fintype.equivOfCardEq h1
  let f2 := Fintype.equivOfCardEq h2
  let e : Equiv.Perm α :=
    { toFun := fun x => if hx : x ∈ S then (f1 ⟨x, hx⟩).1 else (f2 ⟨x, hx⟩).1
      invFun := fun y => if hy : y ∈ T then (f1.symm ⟨y, hy⟩).1 else (f2.symm ⟨y, hy⟩).1
      left_inv := fun x => by
        by_cases hx : x ∈ S
        · simp only [dif_pos hx, dif_pos (f1 ⟨x, hx⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
        · simp only [dif_neg hx, dif_neg (f2 ⟨x, hx⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun y => by
        by_cases hy : y ∈ T
        · simp only [dif_pos hy, dif_pos (f1.symm ⟨y, hy⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
        · simp only [dif_neg hy, dif_neg (f2.symm ⟨y, hy⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply] }
  refine ⟨e, ?_⟩
  intro x
  by_cases hx : x ∈ S
  · simp [e, (f1 ⟨x, hx⟩).2, hx]
  · simp [e, (f2 ⟨x, hx⟩).2, hx]

lemma bal_b_cover (n : Nat) :
    ∃ b1 : Nat, 0 < b1 ∧
      Fintype.card (BalGrp n) = b1 * Wbal n ∧
      ∀ σ : Equiv.Perm (Fin n),
        b1 ≤ ((Finset.univ : Finset (BalGrp n)).filter (fun g => σ ∈ balCubeSet g)).card := by
  set q := n / 2
  set h := n - q
  set mstar := h / 2
  set b1 := q.factorial * mstar.factorial * (h - mstar).factorial
  have hb1_pos : 0 < b1 :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos q) (Nat.factorial_pos mstar))
      (Nat.factorial_pos (h - mstar))
  have hcardG : Fintype.card (BalGrp n) = b1 * Wbal n := by
    simp only [BalGrp, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self h 2)
    unfold Wbal
    have h1 : b1 * (q.factorial * h.factorial * h.choose mstar) =
        q.factorial * (h.choose mstar * mstar.factorial * (h - mstar).factorial) *
        q.factorial * h.factorial := by simp only [b1]; ring
    rw [h1, hch]
    ring
  refine ⟨b1, hb1_pos, hcardG, ?_⟩
  intro σ
  let R0 := (Finset.univ : Finset (Fin n)).filter (fun i : Fin n => i.val < q)
  let R1 := (Finset.univ : Finset (Fin n)).filter (fun i : Fin n => q ≤ i.val)
  let lr : Equiv.Perm (Fin n) → Finset (Fin n) := fun π => R0.filter (fun i => (π i).val < q)
  set j := (lr σ).card
  have hR0_card : R0.card = q := by
    have hbij : R0.card = (Finset.univ : Finset (Fin q)).card := by
      symm
      apply Finset.card_bij (fun x _ => (⟨x.val, by omega⟩ : Fin n))
      · intro x _; simp [R0, x.isLt]
      · intro x1 _ x2 _ heq; exact Fin.ext (congrArg (Fin.val : Fin n → Nat) heq)
      · intro i hi; simp only [R0, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hR1_card : R1.card = h := by
    have hd : Disjoint R0 R1 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [R0, R1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hu : R0 ∪ R1 = Finset.univ := by
      ext i; simp only [R0, R1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    have hs := Finset.card_union_of_disjoint hd
    rw [hu, Finset.card_univ, Fintype.card_fin, hR0_card] at hs
    omega
  have hj_le : j ≤ q := Nat.le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by rw [hR0_card])
  set Layer := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => (lr π).card = j)
  have hact_mul : ∀ g1 g2 : BalGrp n, ∀ π, balAct (g1 * g2) π = balAct g1 (balAct g2 π) := by
    intro g1 g2 π
    unfold balAct balRow balCol
    change splitPerm _ (g1.2.2.1 * g2.2.2.1) (g1.2.2.2 * g2.2.2.2) * π *
        (splitPerm _ (g1.1 * g2.1) (g1.2.1 * g2.2.1))⁻¹ = _
    rw [splitPerm_mul, splitPerm_mul, mul_inv_rev]; group
  have hact_layer : ∀ (g : BalGrp n) (π : Equiv.Perm (Fin n)), (lr (balAct g π)).card = (lr π).card := by
    intro g π
    symm
    apply Finset.card_bij (fun i _ => balRow g i)
    · intro i hi
      simp only [lr, R0, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      refine ⟨(splitPerm_lt_iff _ g.1 g.2.1 i).mpr hi.1, ?_⟩
      unfold balAct
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      exact (splitPerm_lt_iff _ g.2.2.1 g.2.2.2 (π i)).mpr hi.2
    · intro i1 _ i2 _ heq; exact (balRow g).injective heq
    · intro y hy
      simp only [lr, R0, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨(balRow g).symm y, ?_, (balRow g).apply_symm_apply y⟩
      simp only [lr, R0, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : ((balRow g).symm y).val < q := by
        have hiff := splitPerm_lt_iff (Nat.div_le_self n 2) g.1 g.2.1 ((balRow g).symm y)
        change (balRow g ((balRow g).symm y)).val < q ↔ _ at hiff
        rw [(balRow g).apply_symm_apply] at hiff
        exact hiff.mp hy.1
      have h2 : (π ((balRow g).symm y)).val < q := by
        have hact : (balCol g (π ((balRow g).symm y))).val < q := by
          simpa [balAct, Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using hy.2
        exact (splitPerm_lt_iff _ g.2.2.1 g.2.2.2 (π ((balRow g).symm y))).mp hact
      exact ⟨h1, h2⟩
  have htrans : ∀ τ ∈ Layer, ∃ g0 : BalGrp n, balAct g0 σ = τ := by
    intro τ hτ
    have hτj : (lr τ).card = j := (Finset.mem_filter.mp hτ).2
    have hcard0 : ∀ π : Equiv.Perm (Fin n),
        ((Finset.univ : Finset (Fin q)).filter (fun x => (π ⟨x.val, by omega⟩).val < q)).card =
          (lr π).card := by
      intro π
      apply Finset.card_bij (fun x _ => (⟨x.val, by omega⟩ : Fin n))
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [lr, R0, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨x.isLt, hx⟩
      · intro x1 _ x2 _ heq; exact Fin.ext (congrArg (Fin.val : Fin n → Nat) heq)
      · intro i hi
        simp only [lr, R0, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.val, hi.1⟩, by simpa using hi.2, Fin.ext rfl⟩
    have hcard1 : ∀ π : Equiv.Perm (Fin n),
        (lr π).card + ((Finset.univ : Finset (Fin h)).filter
          (fun x => (π ⟨q + x.val, by omega⟩).val < q)).card = q := by
      intro π
      have hbij : ((Finset.univ : Finset (Fin h)).filter
            (fun x => (π ⟨q + x.val, by omega⟩).val < q)).card =
          (R1.filter (fun i => (π i).val < q)).card := by
        apply Finset.card_bij (fun x _ => (⟨q + x.val, by omega⟩ : Fin n))
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by omega, hx⟩
        · intro x1 _ x2 _ heq
          have hv := congrArg (Fin.val : Fin n → Nat) heq; dsimp only at hv; exact Fin.ext (by omega)
        · intro i hi
          simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine ⟨⟨i.val - q, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have heqi : (⟨q + (i.val - q), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
          rw [heqi]; exact hi.2
      rw [hbij]
      have hd : Disjoint (lr π) (R1.filter (fun i => (π i).val < q)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [lr, R0, R1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hu : lr π ∪ R1.filter (fun i => (π i).val < q) = R0.image π.symm := by
        ext i
        simp only [lr, R0, R1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro (⟨_, hlt⟩ | ⟨_, hlt⟩) <;> exact ⟨π i, hlt, π.symm_apply_apply i⟩
        · rintro ⟨y, hy, rfl⟩
          rw [π.apply_symm_apply]
          by_cases hlt : (π.symm y).val < q
          · exact Or.inl ⟨hlt, hy⟩
          · exact Or.inr ⟨by omega, hy⟩
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_image_of_injective _ π.symm.injective, hR0_card]
    let A0 := (Finset.univ : Finset (Fin q)).filter (fun x => (σ ⟨x.val, by omega⟩).val < q)
    let B0 := (Finset.univ : Finset (Fin q)).filter (fun x => (τ ⟨x.val, by omega⟩).val < q)
    have hAB0 : A0.card = B0.card := by rw [hcard0 σ, hcard0 τ, hτj]
    obtain ⟨ρ0, hρ0⟩ := perm_mapping_subset A0 B0 hAB0
    let A1 := (Finset.univ : Finset (Fin h)).filter (fun x => (σ ⟨q + x.val, by omega⟩).val < q)
    let B1 := (Finset.univ : Finset (Fin h)).filter (fun x => (τ ⟨q + x.val, by omega⟩).val < q)
    have hAB1 : A1.card = B1.card := by
      dsimp only [A1, B1]; have h1 := hcard1 σ; have h2 := hcard1 τ; omega
    obtain ⟨ρ1, hρ1⟩ := perm_mapping_subset A1 B1 hAB1
    set ρ := splitPerm (Nat.div_le_self n 2) ρ0 ρ1
    have hρ_iff : ∀ i : Fin n, (τ (ρ i)).val < q ↔ (σ i).val < q := by
      intro i
      by_cases hi : i.val < q
      · have hmem := hρ0 ⟨i.val, hi⟩
        simp only [A0, B0, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        have hi' : i.val < n / 2 := hi
        have hρi : ρ i = ⟨(ρ0 ⟨i.val, hi⟩).val, by omega⟩ := by simp [ρ, splitPerm, dif_pos hi']
        rw [hρi]; simpa using hmem
      · have hmem := hρ1 ⟨i.val - q, by omega⟩
        simp only [A1, B1, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        have hi' : ¬ i.val < n / 2 := hi
        have hρi : ρ i = ⟨q + (ρ1 ⟨i.val - q, by omega⟩).val, by omega⟩ := by
          apply Fin.ext; simp [ρ, splitPerm, dif_neg hi', q]
        have heqi : (⟨q + (i.val - q), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
        rw [hρi]; rw [heqi] at hmem; exact hmem
    set γ : Equiv.Perm (Fin n) := τ * ρ * σ⁻¹
    have hγ_pres : ∀ y : Fin n, (γ y).val < q ↔ y.val < q := by
      intro y; simp only [γ, Equiv.Perm.mul_apply]; rw [hρ_iff (σ⁻¹ y)]; simp
    obtain ⟨γ0, γ1, hγeq⟩ := splitPerm_surj (Nat.div_le_self n 2) γ hγ_pres
    refine ⟨(ρ0, ρ1, γ0, γ1), ?_⟩
    unfold balAct balRow balCol; dsimp only; rw [hγeq]; simp only [γ, ρ]; group
  have hunif : ∀ τ ∈ Layer,
      ((Finset.univ : Finset (BalGrp n)).filter (fun g => τ ∈ balCubeSet g)).card =
        ((Finset.univ : Finset (BalGrp n)).filter (fun g => σ ∈ balCubeSet g)).card := by
    intro τ hτ
    obtain ⟨g0, hg0⟩ := htrans τ hτ
    symm
    apply Finset.card_bij (fun g _ => g0 * g)
    · intro g hg
      simp only [balCubeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hg ⊢
      rcases hg with ⟨S, rfl⟩
      exact ⟨S, by rw [hact_mul, hg0]⟩
    · intro g1 _ g2 _ heq; exact mul_left_cancel heq
    · intro g hg
      simp only [balCubeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hg
      rcases hg with ⟨S, hS⟩
      refine ⟨g0⁻¹ * g, ?_, mul_inv_cancel_left g0 g⟩
      simp only [balCubeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨S, ?_⟩
      have h1 : balAct g0 (balAct (g0⁻¹ * g) (balCubePerm S)) = balAct g0 σ := by
        rw [← hact_mul, mul_inv_cancel_left, hS, hg0]
      unfold balAct at h1 ⊢
      have h2 := congrArg (fun π => (balCol g0)⁻¹ * π * balRow g0) h1
      simpa [mul_assoc] using h2
  have hcube_inj : Function.Injective (@balCubePerm n) := by
    intro S1 S2 heq
    ext t
    have hv : (balCubePerm S1 ⟨t.val, by omega⟩).val = (balCubePerm S2 ⟨t.val, by omega⟩).val := by rw [heq]
    have ht : (⟨t.val, t.isLt⟩ : Fin q) = t := Fin.ext rfl
    simp only [balCubePerm, Equiv.coe_fn_mk, dif_pos t.isLt, ht] at hv
    by_cases h1 : t ∈ S1 <;> by_cases h2 : t ∈ S2
    · simp [h1, h2]
    · simp only [if_pos h1, if_neg h2] at hv; omega
    · simp only [if_neg h1, if_pos h2] at hv; omega
    · simp [h1, h2]
  have hcube_lr : ∀ S : Finset (Fin q), (lr (balCubePerm S)).card = q - S.card := by
    intro S
    have hbij : (lr (balCubePerm S)).card = ((Finset.univ : Finset (Fin q)).filter (fun t => t ∉ S)).card := by
      symm
      apply Finset.card_bij (fun t _ => (⟨t.val, by omega⟩ : Fin n))
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [lr, R0, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨t.isLt, ?_⟩
        rw [balCubePerm_lt S t, if_neg ht]
        exact t.isLt
      · intro t1 _ t2 _ heq; exact Fin.ext (congrArg (Fin.val : Fin n → Nat) heq)
      · intro i hi
        simp only [lr, R0, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨⟨i.val, hi.1⟩, ?_, Fin.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hmem
        have hlt := hi.2
        have hi_eq : i = ⟨(⟨i.val, hi.1⟩ : Fin q).val, by omega⟩ := Fin.ext rfl
        rw [hi_eq, balCubePerm_lt S ⟨i.val, hi.1⟩, if_pos hmem] at hlt
        dsimp only at hlt
        omega
    rw [hbij]
    have hd : Disjoint S ((Finset.univ : Finset (Fin q)).filter (fun t => t ∉ S)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_filter.mp h2).2 h1
    have hu : S ∪ (Finset.univ : Finset (Fin q)).filter (fun t => t ∉ S) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hs := Finset.card_union_of_disjoint hd
    rw [hu, Finset.card_univ, Fintype.card_fin] at hs
    omega
  have hcube_layer : ∀ g : BalGrp n, (Layer.filter (fun π => π ∈ balCubeSet g)).card = q.choose j := by
    intro g
    have hbij : (Layer.filter (fun π => π ∈ balCubeSet g)).card =
        ((Finset.univ : Finset (Fin q)).powersetCard (q - j)).card := by
      symm
      apply Finset.card_bij (fun S _ => balAct g (balCubePerm S))
      · intro S hS
        simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
        simp only [Layer, balCubeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨by rw [hact_layer, hcube_lr S, hS]; omega, S, rfl⟩
      · intro S1 _ S2 _ heq
        unfold balAct at heq
        have h1 := congrArg (fun π => (balCol g)⁻¹ * π * balRow g) heq
        have h2 : balCubePerm S1 = balCubePerm S2 := by simpa [mul_assoc] using h1
        exact hcube_inj h2
      · intro π hπ
        simp only [Layer, balCubeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hπ
        rcases hπ.2 with ⟨S, rfl⟩
        refine ⟨S, ?_, rfl⟩
        simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
        have h1 := hπ.1
        rw [hact_layer, hcube_lr S] at h1
        have hSle : S.card ≤ q := by simpa using Finset.card_le_univ S
        omega
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_symm hj_le]
  have hLayer_card : Layer.card = q.choose j * h.choose (q - j) * q.factorial * h.factorial := by
    set Dom := R0.powersetCard j ×ˢ R1.powersetCard (q - j)
    let proj : Equiv.Perm (Fin n) → Finset (Fin n) × Finset (Fin n) :=
      fun π => (lr π, R1.filter (fun i => (π i).val < q))
    have hmaps : ∀ π ∈ Layer, proj π ∈ Dom := by
      intro π hπ
      have hπj : (lr π).card = j := (Finset.mem_filter.mp hπ).2
      simp only [Dom, proj, Finset.mem_product, Finset.mem_powersetCard]
      refine ⟨⟨Finset.filter_subset _ _, hπj⟩, Finset.filter_subset _ _, ?_⟩
      have hd : Disjoint (lr π) (R1.filter (fun i => (π i).val < q)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [lr, R0, R1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hu : lr π ∪ R1.filter (fun i => (π i).val < q) = R0.image π.symm := by
        ext i; simp only [lr, R0, R1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro (⟨_, hlt⟩ | ⟨_, hlt⟩) <;> exact ⟨π i, hlt, π.symm_apply_apply i⟩
        · rintro ⟨y, hy, rfl⟩; rw [π.apply_symm_apply]
          by_cases hlt : (π.symm y).val < q
          · exact Or.inl ⟨hlt, hy⟩
          · exact Or.inr ⟨by omega, hy⟩
      have hs := Finset.card_union_of_disjoint hd
      rw [hu, Finset.card_image_of_injective _ π.symm.injective, hR0_card, hπj] at hs
      omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ p0 ∈ Dom, (Layer.filter (fun π => proj π = p0)).card = q.factorial * h.factorial := by
      rintro ⟨A0, B0⟩ hp0
      simp only [Dom, Finset.mem_product, Finset.mem_powersetCard] at hp0
      rcases hp0 with ⟨⟨h1sub, h1c⟩, ⟨h2sub, h2c⟩⟩
      have hd : Disjoint A0 B0 := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have a1 : i.val < q := (Finset.mem_filter.mp (h1sub h1)).2
        have a2 : q ≤ i.val := (Finset.mem_filter.mp (h2sub h2)).2
        omega
      set U := A0 ∪ B0
      have hUc : U.card = q := by rw [Finset.card_union_of_disjoint hd, h1c, h2c]; omega
      have hfeq : Layer.filter (fun π => proj π = (A0, B0)) =
          (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun π => Finset.univ.filter (fun i => (π i).val < q) = U) := by
        ext π
        simp only [Layer, proj, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h1, h2⟩
          simp only [U]
          rw [← h1, ← h2]
          ext i; simp only [lr, R0, R1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hlt; by_cases hi : i.val < q
            · exact Or.inl ⟨hi, hlt⟩
            · exact Or.inr ⟨by omega, hlt⟩
          · rintro (⟨_, hlt⟩ | ⟨_, hlt⟩) <;> exact hlt
        · intro hun
          have h1 : lr π = A0 := by
            ext i; simp only [lr, R0, Finset.mem_filter, Finset.mem_univ, true_and]
            have hm : i ∈ Finset.univ.filter (fun x => (π x).val < q) ↔ i ∈ U := by rw [hun]
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hm
            constructor
            · rintro ⟨hip, hiq⟩; rcases hm.mp hiq with ha | hb
              · exact ha
              · have := (Finset.mem_filter.mp (h2sub hb)).2; omega
            · intro ha; exact ⟨(Finset.mem_filter.mp (h1sub ha)).2, hm.mpr (Or.inl ha)⟩
          have h2 : R1.filter (fun i => (π i).val < q) = B0 := by
            ext i; simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and]
            have hm : i ∈ Finset.univ.filter (fun x => (π x).val < q) ↔ i ∈ U := by rw [hun]
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hm
            constructor
            · rintro ⟨hip, hiq⟩; rcases hm.mp hiq with ha | hb
              · have := (Finset.mem_filter.mp (h1sub ha)).2; omega
              · exact hb
            · intro hb; exact ⟨(Finset.mem_filter.mp (h2sub hb)).2, hm.mpr (Or.inr hb)⟩
          exact ⟨h1.symm ▸ h1c, h1, h2⟩
      rw [hfeq]
      have hUcomp : (Finset.univ.filter (fun i : Fin n => i ∉ U)).card = h := by
        have hd' : Disjoint U (Finset.univ.filter (fun i : Fin n => i ∉ U)) := by
          rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_filter.mp h2).2 h1
        have hu' : U ∪ Finset.univ.filter (fun i : Fin n => i ∉ U) = Finset.univ := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        have hs := Finset.card_union_of_disjoint hd'
        rw [hu', Finset.card_univ, Fintype.card_fin, hUc] at hs; omega
      have hR0comp : (Finset.univ.filter (fun i : Fin n => i ∉ R0)).card = h := by
        have hd' : Disjoint R0 (Finset.univ.filter (fun i : Fin n => i ∉ R0)) := by
          rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_filter.mp h2).2 h1
        have hu' : R0 ∪ Finset.univ.filter (fun i : Fin n => i ∉ R0) = Finset.univ := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        have hs := Finset.card_union_of_disjoint hd'
        rw [hu', Finset.card_univ, Fintype.card_fin, hR0_card] at hs; omega
      set S0 := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun π => Finset.univ.filter (fun i => (π i).val < q) = U)
      let e : {π : Equiv.Perm (Fin n) // π ∈ S0} ≃
          ({i : Fin n // i ∈ U} ≃ {y : Fin n // y ∈ R0}) ×
          ({i : Fin n // i ∉ U} ≃ {y : Fin n // y ∉ R0}) :=
        { toFun := fun ⟨π, hπ⟩ =>
            have hiff : ∀ i : Fin n, π i ∈ R0 ↔ i ∈ U := by
              intro i; have hm : Finset.univ.filter (fun x => (π x).val < q) = U := (Finset.mem_filter.mp hπ).2
              have h1 : i ∈ Finset.univ.filter (fun x => (π x).val < q) ↔ i ∈ U := by rw [hm]
              simpa [R0] using h1
            have hiff2 : ∀ y : Fin n, π.symm y ∈ U ↔ y ∈ R0 := fun y => by simpa using (hiff (π.symm y)).symm
            ({ toFun := fun x => ⟨π x.1, (hiff x.1).mpr x.2⟩
               invFun := fun y => ⟨π.symm y.1, (hiff2 y.1).mpr y.2⟩
               left_inv := fun x => Subtype.ext (π.symm_apply_apply x.1)
               right_inv := fun y => Subtype.ext (π.apply_symm_apply y.1) },
             { toFun := fun x => ⟨π x.1, fun hm => x.2 ((hiff x.1).mp hm)⟩
               invFun := fun y => ⟨π.symm y.1, fun hm => y.2 ((hiff2 y.1).mp hm)⟩
               left_inv := fun x => Subtype.ext (π.symm_apply_apply x.1)
               right_inv := fun y => Subtype.ext (π.apply_symm_apply y.1) })
          invFun := fun ⟨f1, f2⟩ =>
            let π : Equiv.Perm (Fin n) :=
              { toFun := fun i => if hi : i ∈ U then (f1 ⟨i, hi⟩).1 else (f2 ⟨i, hi⟩).1
                invFun := fun y => if hy : y ∈ R0 then (f1.symm ⟨y, hy⟩).1 else (f2.symm ⟨y, hy⟩).1
                left_inv := fun i => by
                  by_cases hi : i ∈ U
                  · simp only [dif_pos hi, dif_pos (f1 ⟨i, hi⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
                  · simp only [dif_neg hi, dif_neg (f2 ⟨i, hi⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
                right_inv := fun y => by
                  by_cases hy : y ∈ R0
                  · simp only [dif_pos hy, dif_pos (f1.symm ⟨y, hy⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
                  · simp only [dif_neg hy, dif_neg (f2.symm ⟨y, hy⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply] }
            ⟨π, by
              simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hi : i ∈ U
              · have hm : π i ∈ R0 := by simp only [π, Equiv.coe_fn_mk, dif_pos hi]; exact (f1 ⟨i, hi⟩).2
                simp [hi, show (π i).val < q by simpa [R0] using hm]
              · have hm : π i ∉ R0 := by simp only [π, Equiv.coe_fn_mk, dif_neg hi]; exact (f2 ⟨i, hi⟩).2
                simp [hi, show ¬ (π i).val < q by simpa [R0] using hm]⟩
          left_inv := fun ⟨π, _⟩ => by
            apply Subtype.ext; apply Equiv.ext; intro i; by_cases hi : i ∈ U <;> simp [hi]
          right_inv := fun ⟨f1, f2⟩ => by
            apply Prod.ext
            · ext x; simp [x.2]
            · ext x; simp [x.2] }
      have hcard_eqv : ∀ {β1 β2 : Type} [Fintype β1] [Fintype β2] [DecidableEq β1] [DecidableEq β2],
          Fintype.card β1 = Fintype.card β2 → Fintype.card (β1 ≃ β2) = (Fintype.card β1).factorial := by
        intro β1 β2 _ _ _ _ heq
        let eqv := Fintype.equivOfCardEq heq
        have hc : (β1 ≃ β2) ≃ Equiv.Perm β1 :=
          { toFun := fun f => f.trans eqv.symm
            invFun := fun g => g.trans eqv
            left_inv := fun f => by ext x; simp
            right_inv := fun g => by ext x; simp }
        rw [Fintype.card_congr hc, Fintype.card_perm]
      rw [← Fintype.card_coe S0, Fintype.card_congr e, Fintype.card_prod]
      have hc1 : Fintype.card {i : Fin n // i ∈ U} = Fintype.card {y : Fin n // y ∈ R0} := by
        rw [Fintype.card_coe, Fintype.card_coe, hUc, hR0_card]
      have hc2 : Fintype.card {i : Fin n // i ∉ U} = Fintype.card {y : Fin n // y ∉ R0} := by
        rw [Fintype.card_subtype, Fintype.card_subtype, hUcomp, hR0comp]
      rw [hcard_eqv hc1, hcard_eqv hc2, Fintype.card_coe, hUc, Fintype.card_subtype, hUcomp]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    simp only [Dom, Finset.card_product, Finset.card_powersetCard, hR0_card, hR1_card]
    ring
  have hdouble : Layer.card * ((Finset.univ : Finset (BalGrp n)).filter (fun g => σ ∈ balCubeSet g)).card =
      Fintype.card (BalGrp n) * q.choose j := by
    have h1 : Layer.card * ((Finset.univ : Finset (BalGrp n)).filter (fun g => σ ∈ balCubeSet g)).card =
        Layer.sum (fun τ => ((Finset.univ : Finset (BalGrp n)).filter (fun g => τ ∈ balCubeSet g)).card) := by
      rw [Finset.sum_congr rfl hunif, Finset.sum_const, smul_eq_mul]
    have h2 : Layer.sum (fun τ => ((Finset.univ : Finset (BalGrp n)).filter (fun g => τ ∈ balCubeSet g)).card) =
        (Finset.univ : Finset (BalGrp n)).sum (fun g => (Layer.filter (fun τ => τ ∈ balCubeSet g)).card) := by
      have hl : ∀ τ ∈ Layer, ((Finset.univ : Finset (BalGrp n)).filter (fun g => τ ∈ balCubeSet g)).card =
          (Finset.univ : Finset (BalGrp n)).sum (fun g => if τ ∈ balCubeSet g then 1 else 0) :=
        fun _ _ => Finset.card_filter _ _
      have hr : ∀ g ∈ (Finset.univ : Finset (BalGrp n)), (Layer.filter (fun τ => τ ∈ balCubeSet g)).card =
          Layer.sum (fun τ => if τ ∈ balCubeSet g then 1 else 0) :=
        fun _ _ => Finset.card_filter _ _
      rw [Finset.sum_congr rfl hl, Finset.sum_comm, Finset.sum_congr rfl hr]
    have h3 : (Finset.univ : Finset (BalGrp n)).sum (fun g => (Layer.filter (fun τ => τ ∈ balCubeSet g)).card) =
        Fintype.card (BalGrp n) * q.choose j := by
      rw [Finset.sum_congr rfl (fun g _ => hcube_layer g), Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact h1.trans (h2.trans h3)
  rw [hLayer_card, hcardG] at hdouble
  have hch_pos : 0 < h.choose (q - j) := Nat.choose_pos (by omega)
  have hch_le : h.choose (q - j) ≤ h.choose mstar := choose_le_central h (q - j)
  have hfac_pos : 0 < q.choose j * q.factorial * h.factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.choose_pos hj_le) (Nat.factorial_pos q)) (Nat.factorial_pos h)
  have hmul_eq : h.choose (q - j) * ((Finset.univ : Finset (BalGrp n)).filter (fun g => σ ∈ balCubeSet g)).card *
      (q.choose j * q.factorial * h.factorial) =
      b1 * h.choose mstar * (q.choose j * q.factorial * h.factorial) := by
    have hl : h.choose (q - j) * ((Finset.univ : Finset (BalGrp n)).filter (fun g => σ ∈ balCubeSet g)).card *
        (q.choose j * q.factorial * h.factorial) =
        q.choose j * h.choose (q - j) * q.factorial * h.factorial *
        ((Finset.univ : Finset (BalGrp n)).filter (fun g => σ ∈ balCubeSet g)).card := by ring
    have hr : b1 * h.choose mstar * (q.choose j * q.factorial * h.factorial) =
        b1 * Wbal n * q.choose j := by unfold Wbal; ring
    rw [hl, hr, hdouble]
  have hcancel := Nat.eq_of_mul_eq_mul_right hfac_pos hmul_eq
  have hle_mul : h.choose (q - j) * b1 ≤
      h.choose (q - j) * ((Finset.univ : Finset (BalGrp n)).filter (fun g => σ ∈ balCubeSet g)).card := by
    rw [hcancel, Nat.mul_comm]
    exact Nat.mul_le_mul_left b1 hch_le
  exact Nat.le_of_mul_le_mul_left hle_mul hch_pos

lemma greedy_set_cover {U ι : Type*} [Fintype U] [Fintype ι] [DecidableEq U]
    (S : ι → Finset U) (B W : Nat) (hB : 0 < B) (hW : 0 < W)
    (hcard : Fintype.card ι = B * W)
    (hcov : ∀ u : U, B ≤ ((Finset.univ : Finset ι).filter (fun i => u ∈ S i)).card)
    (L : Nat) (hL : (Fintype.card U : ℝ) * Real.exp (- (L : ℝ) / (W : ℝ)) < 1) :
    ∃ f : Fin L → ι, ∀ u : U, ∃ k : Fin L, u ∈ S (f k) := by
  have hstep : ∀ R : Finset U, R.Nonempty →
      ∃ i : ι, (R.card : ℝ) / (W : ℝ) ≤ ((R ∩ S i).card : ℝ) := by
    intro R hR
    have hne : (Finset.univ : Finset ι).Nonempty := by
      have hpos : 0 < Fintype.card ι := by rw [hcard]; exact Nat.mul_pos hB hW
      exact Finset.card_pos.mp (by rwa [Finset.card_univ])
    obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image (Finset.univ : Finset ι) (fun i => (R ∩ S i).card) hne
    refine ⟨i0, ?_⟩
    have hdouble : B * R.card ≤ (Finset.univ : Finset ι).sum (fun i => (R ∩ S i).card) := by
      have h1 : B * R.card ≤ R.sum (fun u => ((Finset.univ : Finset ι).filter (fun i => u ∈ S i)).card) := by
        calc
          B * R.card = R.sum (fun _ => B) := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
          _ ≤ _ := Finset.sum_le_sum (fun u _ => hcov u)
      have h2 : R.sum (fun u => ((Finset.univ : Finset ι).filter (fun i => u ∈ S i)).card) =
          (Finset.univ : Finset ι).sum (fun i => (R ∩ S i).card) := by
        have hl : ∀ u ∈ R, ((Finset.univ : Finset ι).filter (fun i => u ∈ S i)).card =
            (Finset.univ : Finset ι).sum (fun i => if u ∈ S i then 1 else 0) :=
          fun _ _ => Finset.card_filter _ _
        have hr : ∀ i ∈ (Finset.univ : Finset ι), (R ∩ S i).card =
            R.sum (fun u => if u ∈ S i then 1 else 0) := by
          intro i _
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
        rw [Finset.sum_congr rfl hl, Finset.sum_comm, Finset.sum_congr rfl hr]
      exact h2 ▸ h1
    have hsum_le : (Finset.univ : Finset ι).sum (fun i => (R ∩ S i).card) ≤
        B * W * (R ∩ S i0).card := by
      calc
        (Finset.univ : Finset ι).sum (fun i => (R ∩ S i).card)
          ≤ (Finset.univ : Finset ι).sum (fun _ => (R ∩ S i0).card) :=
            Finset.sum_le_sum (fun i _ => hi0_max i (Finset.mem_univ i))
        _ = B * W * (R ∩ S i0).card := by
            rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]
    have hnat : R.card ≤ W * (R ∩ S i0).card := by
      have : B * R.card ≤ B * (W * (R ∩ S i0).card) := by
        rw [← Nat.mul_assoc]; exact Nat.le_trans hdouble hsum_le
      exact Nat.le_of_mul_le_mul_left this hB
    have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
    rw [div_le_iff₀ hW_pos, mul_comm]
    exact_mod_cast hnat
  have hiter : ∀ k : Nat, ∃ (f : Fin k → ι),
      (((Finset.univ : Finset U).filter (fun u => ∀ j : Fin k, u ∉ S (f j))).card : ℝ) ≤
        (Fintype.card U : ℝ) * Real.exp (- (k : ℝ) / (W : ℝ)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun j => Fin.elim0 j, ?_⟩
      simp
    | succ k ih =>
      rcases ih with ⟨fk, hfk⟩
      set R := (Finset.univ : Finset U).filter (fun u => ∀ j : Fin k, u ∉ S (fk j))
      by_cases hR : R.Nonempty
      · obtain ⟨i0, hi0⟩ := hstep R hR
        let fk1 : Fin (k + 1) → ι := fun j => if hj : j.val < k then fk ⟨j.val, hj⟩ else i0
        refine ⟨fk1, ?_⟩
        set R1 := (Finset.univ : Finset U).filter (fun u => ∀ j : Fin (k + 1), u ∉ S (fk1 j))
        have hR1_eq : R1 = R \ (R ∩ S i0) := by
          ext u
          simp only [R1, R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_inter]
          constructor
          · intro hall
            refine ⟨fun j => ?_, fun h => ?_⟩
            · have := hall ⟨j.val, by omega⟩
              simpa [fk1, dif_pos j.isLt] using this
            · have := hall ⟨k, Nat.lt_succ_self k⟩
              have hnk : ¬ k < k := lt_irrefl k
              simp only [fk1, dif_neg hnk] at this
              exact this h.2
          · rintro ⟨hRk, hnot⟩ j
            by_cases hj : j.val < k
            · simp only [fk1, dif_pos hj]; exact hRk ⟨j.val, hj⟩
            · simp only [fk1, dif_neg hj]
              intro hm; exact hnot ⟨hRk, hm⟩
        have hcard1 : (R1.card : ℝ) = (R.card : ℝ) - ((R ∩ S i0).card : ℝ) := by
          rw [hR1_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_left]
          rw [Nat.cast_sub (Finset.card_le_card Finset.inter_subset_left)]
        have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
        have hshrink : (R1.card : ℝ) ≤ (R.card : ℝ) * Real.exp (- 1 / (W : ℝ)) := by
          have h1 : (R1.card : ℝ) ≤ (R.card : ℝ) * (1 - 1 / (W : ℝ)) := by
            have hrew : (R.card : ℝ) * (1 - 1 / (W : ℝ)) = (R.card : ℝ) - (R.card : ℝ) / (W : ℝ) := by ring
            rw [hcard1, hrew]; linarith
          have h2 : 1 - 1 / (W : ℝ) ≤ Real.exp (- 1 / (W : ℝ)) := by
            have hrew : 1 - 1 / (W : ℝ) = (- 1 / (W : ℝ)) + 1 := by ring
            rw [hrew]; exact Real.add_one_le_exp (- 1 / (W : ℝ))
          exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
        calc
          (R1.card : ℝ) ≤ (R.card : ℝ) * Real.exp (- 1 / (W : ℝ)) := hshrink
          _ ≤ ((Fintype.card U : ℝ) * Real.exp (- (k : ℝ) / (W : ℝ))) * Real.exp (- 1 / (W : ℝ)) :=
            mul_le_mul_of_nonneg_right hfk (le_of_lt (Real.exp_pos _))
          _ = (Fintype.card U : ℝ) * Real.exp (- ((k + 1 : Nat) : ℝ) / (W : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2; push_cast; ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hR
        have hne_i : Nonempty ι := by
          have hpos : 0 < Fintype.card ι := by rw [hcard]; exact Nat.mul_pos hB hW
          exact Fintype.card_pos_iff.mp hpos
        obtain ⟨i0⟩ := hne_i
        let fk1 : Fin (k + 1) → ι := fun j => if hj : j.val < k then fk ⟨j.val, hj⟩ else i0
        refine ⟨fk1, ?_⟩
        have hemp : (Finset.univ : Finset U).filter (fun u => ∀ j : Fin (k + 1), u ∉ S (fk1 j)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro u _ hall
          have hmem : u ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun j => by
            have := hall ⟨j.val, by omega⟩
            simpa [fk1, dif_pos j.isLt] using this⟩
          rw [hR] at hmem
          exact Finset.notMem_empty u hmem
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        positivity
  obtain ⟨f, hf⟩ := hiter L
  refine ⟨f, ?_⟩
  intro u
  by_contra hnone
  push Not at hnone
  have hmem : u ∈ (Finset.univ : Finset U).filter (fun v => ∀ j : Fin L, v ∉ S (f j)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, hnone⟩
  have hge1 : (1 : ℝ) ≤ (((Finset.univ : Finset U).filter (fun v => ∀ j : Fin L, v ∉ S (f j))).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨u, hmem⟩
  linarith

inductive Vtx (n m d : Nat) where
  | board : Fin m → Fin n → Fin n → Vtx n m d
  | del : Fin d → Vtx n m d
  | partS : Fin d → Vtx n m d
  | partN : Fin d → Vtx n m d
  | swA : (Fin d → Bool) → Fin m → Fin (n / 2) → Vtx n m d
  | swB : (Fin d → Bool) → Fin m → Fin (n / 2) → Vtx n m d
  | swC : (Fin d → Bool) → Fin m → Vtx n m d
  deriving DecidableEq

def vtxEquivSum (n m d : Nat) :
    Vtx n m d ≃
      ((Fin m × Fin n × Fin n) ⊕ Fin d ⊕ Fin d ⊕ Fin d ⊕
        ((Fin d → Bool) × Fin m × Fin (n / 2)) ⊕
        ((Fin d → Bool) × Fin m × Fin (n / 2)) ⊕
        ((Fin d → Bool) × Fin m)) where
  toFun
    | .board t i j => Sum.inl (t, i, j)
    | .del r => Sum.inr (Sum.inl r)
    | .partS r => Sum.inr (Sum.inr (Sum.inl r))
    | .partN r => Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))
    | .swA z t s => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (z, t, s)))))
    | .swB z t s => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (z, t, s))))))
    | .swC z t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (z, t))))))
  invFun
    | Sum.inl (t, i, j) => .board t i j
    | Sum.inr (Sum.inl r) => .del r
    | Sum.inr (Sum.inr (Sum.inl r)) => .partS r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl r))) => .partN r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (z, t, s))))) => .swA z t s
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (z, t, s)))))) => .swB z t s
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (z, t)))))) => .swC z t
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨t, i, j⟩ | r | r | r | ⟨z, t, s⟩ | ⟨z, t, s⟩ | ⟨z, t⟩ <;> rfl

instance instFintypeVtx (n m d : Nat) : Fintype (Vtx n m d) :=
  Fintype.ofEquiv _ (vtxEquivSum n m d).symm

lemma build_graph_from_cubes {n m d : Nat}
    (Q : (Fin d → Bool) → Fin m → BalGrp n)
    (hQ_cov : ∀ σ : Fin m → Equiv.Perm (Fin n), ∃ z : Fin d → Bool, ∀ t : Fin m, σ t ∈ balCubeSet (Q z t)) :
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : Fin m × (Fin n × Fin n) → Fin N) (D S : Finset (Fin N)),
      D.card = d ∧
      (∀ v, 0 < w v) ∧
      (∀ e ∈ G, e.1 < e.2) ∧
      Function.Injective p ∧
      (∀ z, p z ∉ D) ∧
      (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      let sel := fun (C : Finset (Fin N)) => cov C ∧ (∀ E : Finset (Fin N), cov E → C.sum w ≤ E.sum w)
      let reads := fun (C : Finset (Fin N)) (σ : Fin m → Equiv.Perm (Fin n)) =>
        ∀ t i j, p (t, i, j) ∈ C ↔ σ t i = j
      (∀ C, sel C → ∃ σ, reads C σ) ∧
      ∀ σ : Fin m → Equiv.Perm (Fin n),
        1 ≤ (cfilter (fun Z => ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ) D.powerset).card := by
  set q := n / 2
  set odd := n % 2
  set N := Fintype.card (Vtx n m d)
  let eV : Vtx n m d ≃ Fin N := Fintype.equivFin (Vtx n m d)
  let W : Nat := m * n + 10
  let B : Nat := 2 ^ d * m * (2 * q + 1) * W + m * n ^ 2 + W + 10
  let wV : Vtx n m d → Nat := fun v => match v with
    | .board _ _ _ => 1
    | .del _ => 2 * B
    | .partS _ => B
    | .partN _ => B
    | .swA _ _ _ => W
    | .swB _ _ _ => W
    | .swC _ _ => W
  let shoreV : Vtx n m d → Bool := fun v => match v with
    | .board _ i j => decide (i.val < q ↔ j.val < q)
    | .del _ => false
    | .partS _ => true
    | .partN _ => false
    | .swA _ _ _ => false
    | .swB _ _ _ => true
    | .swC _ _ => false
  let r0 (z : Fin d → Bool) (t : Fin m) (s : Fin q) : Fin n :=
    balRow (Q z t) ⟨s.val, by omega⟩
  let r1 (z : Fin d → Bool) (t : Fin m) (s : Fin q) : Fin n :=
    balRow (Q z t) ⟨q + s.val, by omega⟩
  let c0 (z : Fin d → Bool) (t : Fin m) (s : Fin q) : Fin n :=
    balCol (Q z t) ⟨s.val, by omega⟩
  let c1 (z : Fin d → Bool) (t : Fin m) (s : Fin q) : Fin n :=
    balCol (Q z t) ⟨q + s.val, by omega⟩
  let adj : Vtx n m d → Vtx n m d → Prop := fun u v =>
    (∃ r : Fin d, (u = .del r ∧ (v = .partS r ∨ v = .partN r))) ∨
    (∃ (z : Fin d → Bool) (t : Fin m) (s : Fin q),
      (u = .swA z t s ∧ v = .swB z t s) ∨
      (u = .swA z t s ∧ (v = .board t (r0 z t s) (c0 z t s) ∨ v = .board t (r1 z t s) (c1 z t s))) ∨
      (u = .swB z t s ∧ (v = .board t (r0 z t s) (c1 z t s) ∨ v = .board t (r1 z t s) (c0 z t s))) ∨
      (∃ r : Fin d, z r = true ∧ (u = .del r ∧ (v = .swA z t s ∨ v = .swB z t s))) ∨
      (∃ r : Fin d, z r = false ∧ ((u = .partS r ∧ v = .swA z t s) ∨ (u = .partN r ∧ v = .swB z t s)))) ∨
    (∃ (hodd : n % 2 = 1) (z : Fin d → Bool) (t : Fin m),
      (u = .swC z t ∧ v = .board t (balRow (Q z t) ⟨2 * q, by omega⟩) (balCol (Q z t) ⟨2 * q, by omega⟩)) ∨
      (∃ r : Fin d, z r = true ∧ u = .del r ∧ v = .swC z t) ∨
      (∃ r : Fin d, z r = false ∧ u = .partS r ∧ v = .swC z t))
  have hadj_ne : ∀ u v, adj u v → u ≠ v := by
    intro u v h
    rcases h with ⟨r, rfl, rfl | rfl⟩ |
      ⟨z, t, s, ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
        ⟨r, _, rfl, rfl | rfl⟩ | ⟨r, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ |
      ⟨_, z, t, ⟨rfl, rfl⟩ | ⟨r, _, rfl, rfl⟩ | ⟨r, _, rfl, rfl⟩⟩ <;> simp
  have hadj_bip : ∀ u v, adj u v → (∀ r, u ≠ .del r) → (∀ r, v ≠ .del r) → shoreV u ≠ shoreV v := by
    intro u v h hu hv
    have hr0_lt : ∀ z t s, (r0 z t s).val < q := fun z t s =>
      (splitPerm_lt_iff (Nat.div_le_self n 2) _ _ ⟨s.val, by omega⟩).mpr s.isLt
    have hr1_ge : ∀ z t s, ¬ (r1 z t s).val < q := fun z t s => by
      rw [show r1 z t s = splitPerm (Nat.div_le_self n 2) (Q z t).1 (Q z t).2.1 ⟨q + s.val, by omega⟩ from rfl,
        splitPerm_lt_iff]; dsimp only; omega
    have hc0_lt : ∀ z t s, (c0 z t s).val < q := fun z t s =>
      (splitPerm_lt_iff (Nat.div_le_self n 2) _ _ ⟨s.val, by omega⟩).mpr s.isLt
    have hc1_ge : ∀ z t s, ¬ (c1 z t s).val < q := fun z t s => by
      rw [show c1 z t s = splitPerm (Nat.div_le_self n 2) (Q z t).2.2.1 (Q z t).2.2.2 ⟨q + s.val, by omega⟩ from rfl,
        splitPerm_lt_iff]; dsimp only; omega
    rcases h with ⟨r, rfl, _⟩ |
      ⟨z, t, s, ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
        ⟨r, _, rfl, _⟩ | ⟨r, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ |
      ⟨hodd, z, t, ⟨rfl, rfl⟩ | ⟨r, _, rfl, _⟩ | ⟨r, _, rfl, rfl⟩⟩
    · exact False.elim (hu r rfl)
    · simp [shoreV]
    · simp [shoreV, hr0_lt z t s, hc0_lt z t s]
    · simp [shoreV, hr1_ge z t s, hc1_ge z t s]
    · simp [shoreV, hr0_lt z t s, hc1_ge z t s]
    · simp [shoreV, hr1_ge z t s, hc0_lt z t s]
    · exact False.elim (hu r rfl)
    · simp [shoreV]
    · simp [shoreV]
    · have h2r : ¬ (balRow (Q z t) ⟨2 * q, by omega⟩).val < q := by
        rw [show balRow (Q z t) ⟨2 * q, by omega⟩ = splitPerm (Nat.div_le_self n 2) (Q z t).1 (Q z t).2.1 ⟨2 * q, by omega⟩ from rfl,
          splitPerm_lt_iff]; dsimp only; omega
      have h2c : ¬ (balCol (Q z t) ⟨2 * q, by omega⟩).val < q := by
        rw [show balCol (Q z t) ⟨2 * q, by omega⟩ = splitPerm (Nat.div_le_self n 2) (Q z t).2.2.1 (Q z t).2.2.2 ⟨2 * q, by omega⟩ from rfl,
          splitPerm_lt_iff]; dsimp only; omega
      simp [shoreV, h2r, h2c]
    · exact False.elim (hu r rfl)
    · simp [shoreV]
  let G : Finset (Fin N × Fin N) :=
    cfilter (fun e : Fin N × Fin N => e.1 < e.2 ∧ (adj (eV.symm e.1) (eV.symm e.2) ∨ adj (eV.symm e.2) (eV.symm e.1))) Finset.univ
  let w : Fin N → Nat := fun v => wV (eV.symm v)
  let p : Fin m × (Fin n × Fin n) → Fin N := fun z => eV (.board z.1 z.2.1 z.2.2)
  let D : Finset (Fin N) := (Finset.univ : Finset (Fin d)).image (fun r => eV (.del r))
  let S : Finset (Fin N) := (Finset.univ : Finset (Fin N)).filter (fun v => shoreV (eV.symm v) = true)
  have hD_card : D.card = d := by
    rw [Finset.card_image_of_injective _ (fun r1 r2 h => by have := eV.injective h; cases this; rfl),
      Finset.card_univ, Fintype.card_fin]
  have hw_pos : ∀ v, 0 < w v := by
    intro v; simp only [w]; cases eV.symm v <;> simp [wV, W, B]
  have hG_lt : ∀ e ∈ G, e.1 < e.2 := fun e he => (mem_cfilter.mp he).2.1
  have hp_inj : Function.Injective p := by
    intro ⟨t1, i1, j1⟩ ⟨t2, i2, j2⟩ h
    have := eV.injective h; cases this; rfl
  have hp_notD : ∀ z, p z ∉ D := by
    rintro ⟨t, i, j⟩ hm
    simp only [D, p, Finset.mem_image, Finset.mem_univ, true_and] at hm
    rcases hm with ⟨r, h⟩
    have := eV.injective h; cases this
  have hG_bip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S) := by
    intro e he h1D h2D
    have h1 : ∀ r, eV.symm e.1 ≠ .del r := fun r h =>
      h1D (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by rw [← h, eV.apply_symm_apply]⟩)
    have h2 : ∀ r, eV.symm e.2 ≠ .del r := fun r h =>
      h2D (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by rw [← h, eV.apply_symm_apply]⟩)
    have hne : shoreV (eV.symm e.1) ≠ shoreV (eV.symm e.2) := by
      rcases (mem_cfilter.mp he).2.2 with hadj | hadj
      · exact hadj_bip _ _ hadj h1 h2
      · exact (hadj_bip _ _ hadj h2 h1).symm
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hs1 : shoreV (eV.symm e.1) <;> cases hs2 : shoreV (eV.symm e.2)
    · exact False.elim (hne (hs1.trans hs2.symm))
    · simp
    · simp
    · exact False.elim (hne (hs1.trans hs2.symm))
  have hcov_iff : ∀ C : Finset (Fin N), (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ↔
      ∀ u v : Vtx n m d, adj u v → eV u ∈ C ∨ eV v ∈ C := by
    intro C
    constructor
    · intro hC u v hadj
      have hne : eV u ≠ eV v := fun h => hadj_ne u v hadj (eV.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hC (eV u, eV v) (mem_cfilter.mpr ⟨Finset.mem_univ _, hlt, Or.inl (by simpa using hadj)⟩)
      · exact (hC (eV v, eV u) (mem_cfilter.mpr ⟨Finset.mem_univ _, hgt, Or.inr (by simpa using hadj)⟩)).symm
    · intro hC e he
      rcases (mem_cfilter.mp he).2.2 with hadj | hadj
      · simpa using hC (eV.symm e.1) (eV.symm e.2) hadj
      · simpa [or_comm] using hC (eV.symm e.2) (eV.symm e.1) hadj
  let MinW : Nat := 2 * d * B + (2 ^ d - 1) * m * (2 * q + odd) * W + m * q * W + m * n
  let buildC (z : Fin d → Bool) (T : Fin m → Finset (Fin q)) : Finset (Fin N) :=
    (cfilter (fun v : Vtx n m d => match v with
      | .del r => z r = true
      | .partS r => z r = false
      | .partN r => z r = false
      | .swA z' t s => z' ≠ z ∨ s ∈ T t
      | .swB z' t s => z' ≠ z ∨ s ∉ T t
      | .swC z' _ => n % 2 = 1 ∧ z' ≠ z
      | .board t i j => balAct (Q z t) (balCubePerm (T t)) i = j) Finset.univ).image eV
  have hmem_buildC : ∀ z T v, eV v ∈ buildC z T ↔
      (match v with
        | .del r => z r = true
        | .partS r => z r = false
        | .partN r => z r = false
        | .swA z' t s => z' ≠ z ∨ s ∈ T t
        | .swB z' t s => z' ≠ z ∨ s ∉ T t
        | .swC z' _ => n % 2 = 1 ∧ z' ≠ z
        | .board t i j => balAct (Q z t) (balCubePerm (T t)) i = j) := by
    intro z T v
    simp only [buildC, Finset.mem_image, mem_cfilter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v', hv', heq⟩; rw [← eV.injective heq]; exact hv'
    · intro hv; exact ⟨v, hv, rfl⟩
  have hbuild_cov : ∀ z T, ∀ e ∈ G, e.1 ∈ buildC z T ∨ e.2 ∈ buildC z T := by
    intro z T
    rw [hcov_iff]
    intro u v hadj
    rcases hadj with ⟨r, rfl, rfl | rfl⟩ |
      ⟨z', t, s, ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
        ⟨r, hzr, rfl, rfl | rfl⟩ | ⟨r, hzr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ |
      ⟨hodd, z', t, ⟨rfl, rfl⟩ | ⟨r, hzr, rfl, rfl⟩ | ⟨r, hzr, rfl, rfl⟩⟩
    · simp only [hmem_buildC]; cases z r <;> simp
    · simp only [hmem_buildC]; cases z r <;> simp
    · simp only [hmem_buildC]; by_cases hs : s ∈ T t <;> simp [hs]
    · simp only [hmem_buildC]
      by_cases hzz : z' = z
      · subst hzz
        by_cases hs : s ∈ T t
        · left; exact Or.inr hs
        · right; simp only [r0, c0, balAct, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          congr 1; rw [balCubePerm_lt (T t) s, if_neg hs]
      · left; exact Or.inl hzz
    · simp only [hmem_buildC]
      by_cases hzz : z' = z
      · subst hzz
        by_cases hs : s ∈ T t
        · left; exact Or.inr hs
        · right; simp only [r1, c1, balAct, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          congr 1; rw [balCubePerm_mid (T t) s, if_neg hs]
      · left; exact Or.inl hzz
    · simp only [hmem_buildC]
      by_cases hzz : z' = z
      · subst hzz
        by_cases hs : s ∈ T t
        · right; simp only [r0, c1, balAct, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          congr 1; rw [balCubePerm_lt (T t) s, if_pos hs]
        · left; exact Or.inr hs
      · left; exact Or.inl hzz
    · simp only [hmem_buildC]
      by_cases hzz : z' = z
      · subst hzz
        by_cases hs : s ∈ T t
        · right; simp only [r1, c0, balAct, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          congr 1; rw [balCubePerm_mid (T t) s, if_pos hs]
        · left; exact Or.inr hs
      · left; exact Or.inl hzz
    · simp only [hmem_buildC]
      by_cases hzz : z' = z
      · subst hzz; left; exact hzr
      · right; exact Or.inl hzz
    · simp only [hmem_buildC]
      by_cases hzz : z' = z
      · subst hzz; left; exact hzr
      · right; exact Or.inl hzz
    · simp only [hmem_buildC]
      by_cases hzz : z' = z
      · subst hzz; left; exact hzr
      · right; exact Or.inl hzz
    · simp only [hmem_buildC]
      by_cases hzz : z' = z
      · subst hzz; left; exact hzr
      · right; exact Or.inl hzz
    · simp only [hmem_buildC]
      by_cases hzz : z' = z
      · subst hzz
        right; simp only [balAct, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        congr 1; exact balCubePerm_last (T t) hodd
      · left; exact ⟨hodd, hzz⟩
    · simp only [hmem_buildC]
      by_cases hzz : z' = z
      · subst hzz; left; exact hzr
      · right; exact ⟨hodd, hzz⟩
    · simp only [hmem_buildC]
      by_cases hzz : z' = z
      · subst hzz; left; exact hzr
      · right; exact ⟨hodd, hzz⟩
  have hsum_vtx : ∀ C : Finset (Fin N),
      C.sum w =
        (∑ r : Fin d, ((if eV (.del r) ∈ C then 2 * B else 0) +
          (if eV (.partS r) ∈ C then B else 0) + (if eV (.partN r) ∈ C then B else 0))) +
        (∑ z' : Fin d → Bool, ∑ t : Fin m, ∑ s : Fin q,
          ((if eV (.swA z' t s) ∈ C then W else 0) + (if eV (.swB z' t s) ∈ C then W else 0))) +
        (∑ z' : Fin d → Bool, ∑ t : Fin m, if eV (.swC z' t) ∈ C then W else 0) +
        (∑ t : Fin m, ∑ i : Fin n, ∑ j : Fin n, if eV (.board t i j) ∈ C then 1 else 0) := by
    intro C
    have h1 : C.sum w = ∑ v : Vtx n m d, if eV v ∈ C then wV v else 0 := by
      have ha : C.sum w = (Finset.univ : Finset (Fin N)).sum (fun x => if x ∈ C then w x else 0) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [ha, ← Fintype.sum_equiv eV (fun v => if eV v ∈ C then wV v else 0)
        (fun x => if x ∈ C then w x else 0) (fun v => by simp [w])]
    rw [h1]
    have h2 := Fintype.sum_equiv (vtxEquivSum n m d)
      (fun v => if eV v ∈ C then wV v else 0)
      (fun y => if eV ((vtxEquivSum n m d).symm y) ∈ C then wV ((vtxEquivSum n m d).symm y) else 0)
      (fun v => by simp)
    rw [h2]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, vtxEquivSum, Equiv.symm_mk,
      Equiv.coe_fn_mk, wV, Finset.sum_add_distrib]
    ac_rfl
  have hbuild_wt : ∀ z T, (buildC z T).sum w = MinW := by
    intro z T
    rw [hsum_vtx]
    simp_rw [hmem_buildC]
    have h1 : ∑ r : Fin d, ((if z r = true then 2 * B else 0) +
        (if z r = false then B else 0) + (if z r = false then B else 0)) = 2 * d * B := by
      have heach : ∀ r : Fin d, ((if z r = true then 2 * B else 0) +
          (if z r = false then B else 0) + (if z r = false then B else 0)) = 2 * B := by
        intro r; cases z r <;> simp <;> ring
      rw [Finset.sum_congr rfl (fun r _ => heach r), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]; ring
    have h2 : (∑ z' : Fin d → Bool, ∑ t : Fin m, ∑ s : Fin q,
        ((if z' ≠ z ∨ s ∈ T t then W else 0) + (if z' ≠ z ∨ s ∉ T t then W else 0))) =
        (2 ^ d - 1) * m * (2 * q) * W + m * q * W := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
      have hz_part : (∑ t : Fin m, ∑ s : Fin q,
          ((if z ≠ z ∨ s ∈ T t then W else 0) + (if z ≠ z ∨ s ∉ T t then W else 0))) = m * q * W := by
        have hin : ∀ t : Fin m, ∀ s : Fin q,
            ((if z ≠ z ∨ s ∈ T t then W else 0) + (if z ≠ z ∨ s ∉ T t then W else 0)) = W := by
          intro t s; by_cases hs : s ∈ T t <;> simp [hs]
        simp_rw [hin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
      have hother : ((Finset.univ : Finset (Fin d → Bool)).erase z).sum (fun z' =>
          ∑ t : Fin m, ∑ s : Fin q,
            ((if z' ≠ z ∨ s ∈ T t then W else 0) + (if z' ≠ z ∨ s ∉ T t then W else 0))) =
          (2 ^ d - 1) * m * (2 * q) * W := by
        have heach : ∀ z' ∈ (Finset.univ : Finset (Fin d → Bool)).erase z,
            (∑ t : Fin m, ∑ s : Fin q,
              ((if z' ≠ z ∨ s ∈ T t then W else 0) + (if z' ≠ z ∨ s ∉ T t then W else 0))) =
            m * (2 * q) * W := by
          intro z' hz'
          have hne : z' ≠ z := (Finset.mem_erase.mp hz').1
          have hin : ∀ (t : Fin m) (s : Fin q),
              ((if z' ≠ z ∨ s ∈ T t then W else 0) + (if z' ≠ z ∨ s ∉ T t then W else 0)) = 2 * W := by
            intro t s; rw [if_pos (Or.inl hne), if_pos (Or.inl hne)]; ring
          simp_rw [hin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
        rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z),
          Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
        ring
      rw [hz_part, hother]; ring
    have h3 : (∑ z' : Fin d → Bool, ∑ t : Fin m, if n % 2 = 1 ∧ z' ≠ z then W else 0) =
        (2 ^ d - 1) * m * odd * W := by
      by_cases hodd : n % 2 = 1
      · have hodd_eq : odd = 1 := hodd
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
        have hz0 : (∑ t : Fin m, if n % 2 = 1 ∧ z ≠ z then W else 0) = 0 := by simp
        have hoth : ((Finset.univ : Finset (Fin d → Bool)).erase z).sum (fun z' =>
            ∑ t : Fin m, if n % 2 = 1 ∧ z' ≠ z then W else 0) = (2 ^ d - 1) * m * W := by
          have heach : ∀ z' ∈ (Finset.univ : Finset (Fin d → Bool)).erase z,
              (∑ t : Fin m, if n % 2 = 1 ∧ z' ≠ z then W else 0) = m * W := by
            intro z' hz'
            have hne : z' ≠ z := (Finset.mem_erase.mp hz').1
            simp [hodd, hne]
          rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z),
            Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
          ring
        rw [hz0, hoth, hodd_eq]; ring
      · have hodd_eq : odd = 0 := by omega
        simp [hodd, hodd_eq]
    have h4 : (∑ t : Fin m, ∑ i : Fin n, ∑ j : Fin n,
        if balAct (Q z t) (balCubePerm (T t)) i = j then 1 else 0) = m * n := by
      have hin : ∀ t : Fin m, ∀ i : Fin n,
          (∑ j : Fin n, if balAct (Q z t) (balCubePerm (T t)) i = j then 1 else 0) = 1 := by
        intro t i
        simp
      simp_rw [hin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [h1, h2, h3, h4]
    simp only [MinW]
    ring
  have hcov_lb : ∀ C : Finset (Fin N), (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) →
      MinW ≤ C.sum w ∧
      (C.sum w = MinW →
        ∃ (z : Fin d → Bool) (T : Fin m → Finset (Fin q)),
          ∀ t i j, p (t, i, j) ∈ C ↔ balAct (Q z t) (balCubePerm (T t)) i = j) := by
    intro C hC
    have hCad := (hcov_iff C).mp hC
    let zC : Fin d → Bool := fun r => decide (eV (.del r) ∈ C)
    have hbit_ge : ∀ r : Fin d,
        2 * B ≤ (if eV (.del r) ∈ C then 2 * B else 0) +
          (if eV (.partS r) ∈ C then B else 0) + (if eV (.partN r) ∈ C then B else 0) := by
      intro r
      by_cases hd : eV (.del r) ∈ C
      · simp only [hd, ite_true]; omega
      · have hS : eV (.partS r) ∈ C :=
          (hCad (.del r) (.partS r) (Or.inl ⟨r, rfl, Or.inl rfl⟩)).resolve_left hd
        have hN : eV (.partN r) ∈ C :=
          (hCad (.del r) (.partN r) (Or.inl ⟨r, rfl, Or.inr rfl⟩)).resolve_left hd
        simp only [hd, hS, hN, ite_false, ite_true]; omega
    have hbit_sum : 2 * d * B ≤ ∑ r : Fin d, ((if eV (.del r) ∈ C then 2 * B else 0) +
        (if eV (.partS r) ∈ C then B else 0) + (if eV (.partN r) ∈ C then B else 0)) := by
      calc
        2 * d * B = ∑ _r : Fin d, 2 * B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum (fun r _ => hbit_ge r)
    by_cases hbit_tight : (∑ r : Fin d, ((if eV (.del r) ∈ C then 2 * B else 0) +
        (if eV (.partS r) ∈ C then B else 0) + (if eV (.partN r) ∈ C then B else 0))) = 2 * d * B
    · have hbit_exact : ∀ r : Fin d,
          (eV (.del r) ∈ C → eV (.partS r) ∉ C ∧ eV (.partN r) ∉ C) ∧
          (eV (.del r) ∉ C → eV (.partS r) ∈ C ∧ eV (.partN r) ∈ C) := by
        intro r
        have h1 : (if eV (.del r) ∈ C then 2 * B else 0) +
            (if eV (.partS r) ∈ C then B else 0) + (if eV (.partN r) ∈ C then B else 0) = 2 * B := by
          by_contra hne
          have hgt : 2 * B < (if eV (.del r) ∈ C then 2 * B else 0) +
              (if eV (.partS r) ∈ C then B else 0) + (if eV (.partN r) ∈ C then B else 0) :=
            Nat.lt_of_le_of_ne (hbit_ge r) (Ne.symm hne)
          have hlt := Finset.sum_lt_sum (fun r' _ => hbit_ge r') ⟨r, Finset.mem_univ r, hgt⟩
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
          have hmul : d * (2 * B) = 2 * d * B := by ring
          omega
        by_cases hd : eV (.del r) ∈ C
        · simp only [hd, ite_true] at h1
          refine ⟨fun _ => ⟨?_, ?_⟩, fun hn => False.elim (hn hd)⟩
          · intro hS; simp only [hS, ite_true] at h1; omega
          · intro hN; simp only [hN, ite_true] at h1; omega
        · have hS : eV (.partS r) ∈ C :=
            (hCad (.del r) (.partS r) (Or.inl ⟨r, rfl, Or.inl rfl⟩)).resolve_left hd
          have hN : eV (.partN r) ∈ C :=
            (hCad (.del r) (.partN r) (Or.inl ⟨r, rfl, Or.inr rfl⟩)).resolve_left hd
          exact ⟨fun h => False.elim (hd h), fun _ => ⟨hS, hN⟩⟩
      have hother_sw : ∀ z' : Fin d → Bool, z' ≠ zC →
          (∀ t s, eV (.swA z' t s) ∈ C ∧ eV (.swB z' t s) ∈ C) ∧
          (n % 2 = 1 → ∀ t, eV (.swC z' t) ∈ C) := by
        intro z' hne
        have hex_r : ∃ r : Fin d, z' r ≠ zC r := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        rcases hex_r with ⟨r, hr⟩
        cases hzr : z' r
        · have hzCr : zC r = true := by
            cases h : zC r
            · exact False.elim (hr (hzr.trans h.symm))
            · rfl
          have hd : eV (.del r) ∈ C := of_decide_eq_true hzCr
          obtain ⟨hns, hnn⟩ := (hbit_exact r).1 hd
          refine ⟨fun t s => ⟨?_, ?_⟩, fun hodd t => ?_⟩
          · exact (hCad (.partS r) (.swA z' t s)
              (Or.inr (Or.inl ⟨z', t, s, Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hzr, Or.inl ⟨rfl, rfl⟩⟩)))⟩))).resolve_left hns
          · exact (hCad (.partN r) (.swB z' t s)
              (Or.inr (Or.inl ⟨z', t, s, Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hzr, Or.inr ⟨rfl, rfl⟩⟩)))⟩))).resolve_left hnn
          · exact (hCad (.partS r) (.swC z' t)
              (Or.inr (Or.inr ⟨hodd, z', t, Or.inr (Or.inr ⟨r, hzr, rfl, rfl⟩)⟩))).resolve_left hns
        · have hzCr : zC r = false := by
            cases h : zC r
            · rfl
            · exact False.elim (hr (hzr.trans h.symm))
          have hnd : eV (.del r) ∉ C := of_decide_eq_false hzCr
          refine ⟨fun t s => ⟨?_, ?_⟩, fun hodd t => ?_⟩
          · exact (hCad (.del r) (.swA z' t s)
              (Or.inr (Or.inl ⟨z', t, s, Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hzr, rfl, Or.inl rfl⟩)))⟩))).resolve_left hnd
          · exact (hCad (.del r) (.swB z' t s)
              (Or.inr (Or.inl ⟨z', t, s, Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hzr, rfl, Or.inr rfl⟩)))⟩))).resolve_left hnd
          · exact (hCad (.del r) (.swC z' t)
              (Or.inr (Or.inr ⟨hodd, z', t, Or.inr (Or.inl ⟨r, hzr, rfl, rfl⟩)⟩))).resolve_left hnd
      have hothAB : (2 ^ d - 1) * m * (2 * q) * W ≤
          ((Finset.univ : Finset (Fin d → Bool)).erase zC).sum (fun z' =>
            ∑ t : Fin m, ∑ s : Fin q,
              ((if eV (.swA z' t s) ∈ C then W else 0) + (if eV (.swB z' t s) ∈ C then W else 0))) := by
        have heach : ∀ z' ∈ (Finset.univ : Finset (Fin d → Bool)).erase zC,
            (∑ t : Fin m, ∑ s : Fin q,
              ((if eV (.swA z' t s) ∈ C then W else 0) + (if eV (.swB z' t s) ∈ C then W else 0))) =
            m * (2 * q) * W := by
          intro z' hz'
          have h1 := (hother_sw z' (Finset.mem_erase.mp hz').1).1
          have hin : ∀ t s, ((if eV (.swA z' t s) ∈ C then W else 0) + (if eV (.swB z' t s) ∈ C then W else 0)) = 2 * W := by
            intro t s; rw [if_pos (h1 t s).1, if_pos (h1 t s).2]; ring
          simp_rw [hin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
        rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ zC),
          Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
        have : (2 ^ d - 1) * (m * (2 * q) * W) = (2 ^ d - 1) * m * (2 * q) * W := by ring
        omega
      have hothC : (2 ^ d - 1) * m * odd * W ≤
          ((Finset.univ : Finset (Fin d → Bool)).erase zC).sum (fun z' =>
            ∑ t : Fin m, if eV (.swC z' t) ∈ C then W else 0) := by
        by_cases hodd : n % 2 = 1
        · have heach : ∀ z' ∈ (Finset.univ : Finset (Fin d → Bool)).erase zC,
              (∑ t : Fin m, if eV (.swC z' t) ∈ C then W else 0) = m * W := by
            intro z' hz'
            have h1 := (hother_sw z' (Finset.mem_erase.mp hz').1).2 hodd
            have hin : ∀ t : Fin m, (if eV (.swC z' t) ∈ C then W else 0) = W := fun t => if_pos (h1 t)
            simp_rw [hin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ zC),
            Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
          have hodd_eq : odd = 1 := hodd
          rw [hodd_eq]
          have hmul : (2 ^ d - 1) * (m * W) = (2 ^ d - 1) * m * 1 * W := by ring
          omega
        · have : odd = 0 := by omega
          rw [this]; simp
      have hboard_decomp : ∀ t : Fin m,
          (∑ s : Fin q, ((if eV (.swA zC t s) ∈ C then W else 0) + (if eV (.swB zC t s) ∈ C then W else 0))) +
          (if eV (.swC zC t) ∈ C then W else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if eV (.board t i j) ∈ C then 1 else 0) ≥ q * W + n := by
        intro t
        let block (s : Fin q) : Finset (Fin n × Fin n) :=
          {(r0 zC t s, c0 zC t s), (r1 zC t s, c1 zC t s), (r0 zC t s, c1 zC t s), (r1 zC t s, c0 zC t s)}
        have hr_inj : ∀ s1 s2 : Fin q, r0 zC t s1 ≠ r1 zC t s2 := by
          intro s1 s2 h
          have := (balRow (Q zC t)).injective h
          have hv := congrArg Fin.val this; dsimp only at hv; omega
        have hc_inj : ∀ s1 s2 : Fin q, c0 zC t s1 ≠ c1 zC t s2 := by
          intro s1 s2 h
          have := (balCol (Q zC t)).injective h
          have hv := congrArg Fin.val this; dsimp only at hv; omega
        have hdisj_blk : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin q)) : Set (Fin q)) block := by
          intro s1 _ s2 _ hne
          change Disjoint (block s1) (block s2)
          rw [Finset.disjoint_left]
          intro ⟨i, j⟩ h1 h2
          simp only [block, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h2 with ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
          all_goals
            first
            | exact hr_inj _ _ e1
            | exact hr_inj _ _ e1.symm
            | (have := (balRow (Q zC t)).injective e1; have hv := congrArg Fin.val this; dsimp only at hv; exact hne (Fin.ext (by omega)))
        have hblk_cost : ∀ s : Fin q,
            W + 2 ≤ (if eV (.swA zC t s) ∈ C then W else 0) +
              (if eV (.swB zC t s) ∈ C then W else 0) +
              (block s).sum (fun e => if eV (.board t e.1 e.2) ∈ C then 1 else 0) := by
          intro s
          have hAB := hCad (.swA zC t s) (.swB zC t s) (Or.inr (Or.inl ⟨zC, t, s, Or.inl ⟨rfl, rfl⟩⟩))
          by_cases hA : eV (.swA zC t s) ∈ C
          · by_cases hB : eV (.swB zC t s) ∈ C
            · simp only [hA, hB, ite_true]; omega
            · have hb1 : eV (.board t (r0 zC t s) (c1 zC t s)) ∈ C :=
                (hCad (.swB zC t s) _ (Or.inr (Or.inl ⟨zC, t, s, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩))).resolve_left hB
              have hb2 : eV (.board t (r1 zC t s) (c0 zC t s)) ∈ C :=
                (hCad (.swB zC t s) _ (Or.inr (Or.inl ⟨zC, t, s, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))⟩))).resolve_left hB
              have hne : (r0 zC t s, c1 zC t s) ≠ (r1 zC t s, c0 zC t s) :=
                fun h => hr_inj s s (congrArg Prod.fst h)
              have hsub : ({(r0 zC t s, c1 zC t s), (r1 zC t s, c0 zC t s)} : Finset (Fin n × Fin n)) ⊆ block s := by
                intro x hx; simp only [block, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
              have hge2 : 2 ≤ (block s).sum (fun e => if eV (.board t e.1 e.2) ∈ C then 1 else 0) := by
                calc
                  2 = ({(r0 zC t s, c1 zC t s), (r1 zC t s, c0 zC t s)} : Finset (Fin n × Fin n)).sum
                      (fun e => if eV (.board t e.1 e.2) ∈ C then 1 else 0) := by
                    rw [Finset.sum_pair hne, if_pos hb1, if_pos hb2]
                  _ ≤ _ := Finset.sum_le_sum_of_subset hsub
              simp only [hA, hB, ite_true, ite_false]; omega
          · have hB : eV (.swB zC t s) ∈ C := hAB.resolve_left hA
            have hb1 : eV (.board t (r0 zC t s) (c0 zC t s)) ∈ C :=
              (hCad (.swA zC t s) _ (Or.inr (Or.inl ⟨zC, t, s, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩))).resolve_left hA
            have hb2 : eV (.board t (r1 zC t s) (c1 zC t s)) ∈ C :=
              (hCad (.swA zC t s) _ (Or.inr (Or.inl ⟨zC, t, s, Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩))).resolve_left hA
            have hne : (r0 zC t s, c0 zC t s) ≠ (r1 zC t s, c1 zC t s) :=
              fun h => hr_inj s s (congrArg Prod.fst h)
            have hsub : ({(r0 zC t s, c0 zC t s), (r1 zC t s, c1 zC t s)} : Finset (Fin n × Fin n)) ⊆ block s := by
              intro x hx; simp only [block, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
            have hge2 : 2 ≤ (block s).sum (fun e => if eV (.board t e.1 e.2) ∈ C then 1 else 0) := by
              calc
                2 = ({(r0 zC t s, c0 zC t s), (r1 zC t s, c1 zC t s)} : Finset (Fin n × Fin n)).sum
                    (fun e => if eV (.board t e.1 e.2) ∈ C then 1 else 0) := by
                  rw [Finset.sum_pair hne, if_pos hb1, if_pos hb2]
                _ ≤ _ := Finset.sum_le_sum_of_subset hsub
            simp only [hA, hB, ite_true, ite_false]; omega
        by_cases hodd : n % 2 = 1
        · set eStar : Fin n × Fin n := (balRow (Q zC t) ⟨2 * q, by omega⟩, balCol (Q zC t) ⟨2 * q, by omega⟩)
          have hnot_blk : eStar ∉ (Finset.univ : Finset (Fin q)).biUnion block := by
            intro hm
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, block, Finset.mem_insert,
              Finset.mem_singleton, eStar, Prod.mk.injEq] at hm
            rcases hm with ⟨s, ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩⟩
            all_goals
              (have := (balRow (Q zC t)).injective e1; have hv := congrArg Fin.val this; dsimp only at hv; omega)
          have hC_cost : 1 ≤ (if eV (.swC zC t) ∈ C then W else 0) +
              (if eV (.board t eStar.1 eStar.2) ∈ C then 1 else 0) := by
            by_cases hCsw : eV (.swC zC t) ∈ C
            · simp only [hCsw, ite_true]; omega
            · have hf : eV (.board t eStar.1 eStar.2) ∈ C :=
                (hCad (.swC zC t) _ (Or.inr (Or.inr ⟨hodd, zC, t, Or.inl ⟨rfl, rfl⟩⟩))).resolve_left hCsw
              simp only [hCsw, hf, ite_false, ite_true]; omega
          have hboard_ge : (∑ s : Fin q, (block s).sum (fun e => if eV (.board t e.1 e.2) ∈ C then 1 else 0)) +
              (if eV (.board t eStar.1 eStar.2) ∈ C then 1 else 0) ≤
              ∑ i : Fin n, ∑ j : Fin n, if eV (.board t i j) ∈ C then 1 else 0 := by
            have hprod : (∑ i : Fin n, ∑ j : Fin n, if eV (.board t i j) ∈ C then 1 else 0) =
                (Finset.univ : Finset (Fin n × Fin n)).sum (fun e => if eV (.board t e.1 e.2) ∈ C then 1 else 0) :=
              (Fintype.sum_prod_type (fun e : Fin n × Fin n => if eV (.board t e.1 e.2) ∈ C then 1 else 0)).symm
            rw [hprod]
            have h1 : (insert eStar ((Finset.univ : Finset (Fin q)).biUnion block)).sum
                (fun e => if eV (.board t e.1 e.2) ∈ C then 1 else 0) =
                (if eV (.board t eStar.1 eStar.2) ∈ C then 1 else 0) +
                ∑ s : Fin q, (block s).sum (fun e => if eV (.board t e.1 e.2) ∈ C then 1 else 0) := by
              rw [Finset.sum_insert hnot_blk, Finset.sum_biUnion hdisj_blk]
            have h2 := Finset.sum_le_sum_of_subset (Finset.subset_univ (insert eStar ((Finset.univ : Finset (Fin q)).biUnion block)))
              (f := fun e : Fin n × Fin n => if eV (.board t e.1 e.2) ∈ C then 1 else 0)
            omega
          have hsum_blk : q * (W + 2) ≤
              (∑ s : Fin q, ((if eV (.swA zC t s) ∈ C then W else 0) + (if eV (.swB zC t s) ∈ C then W else 0))) +
              ∑ s : Fin q, (block s).sum (fun e => if eV (.board t e.1 e.2) ∈ C then 1 else 0) := by
            rw [← Finset.sum_add_distrib]
            calc
              q * (W + 2) = ∑ _s : Fin q, (W + 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              _ ≤ _ := Finset.sum_le_sum (fun s _ => hblk_cost s)
          have hmul : q * (W + 2) = q * W + 2 * q := by ring
          omega
        · have hboard_ge : (∑ s : Fin q, (block s).sum (fun e => if eV (.board t e.1 e.2) ∈ C then 1 else 0)) ≤
              ∑ i : Fin n, ∑ j : Fin n, if eV (.board t i j) ∈ C then 1 else 0 := by
            have hprod : (∑ i : Fin n, ∑ j : Fin n, if eV (.board t i j) ∈ C then 1 else 0) =
                (Finset.univ : Finset (Fin n × Fin n)).sum (fun e => if eV (.board t e.1 e.2) ∈ C then 1 else 0) :=
              (Fintype.sum_prod_type (fun e : Fin n × Fin n => if eV (.board t e.1 e.2) ∈ C then 1 else 0)).symm
            rw [hprod, ← Finset.sum_biUnion hdisj_blk]
            exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          have hsum_blk : q * (W + 2) ≤
              (∑ s : Fin q, ((if eV (.swA zC t s) ∈ C then W else 0) + (if eV (.swB zC t s) ∈ C then W else 0))) +
              ∑ s : Fin q, (block s).sum (fun e => if eV (.board t e.1 e.2) ∈ C then 1 else 0) := by
            rw [← Finset.sum_add_distrib]
            calc
              q * (W + 2) = ∑ _s : Fin q, (W + 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              _ ≤ _ := Finset.sum_le_sum (fun s _ => hblk_cost s)
          have hmul : q * (W + 2) = q * W + 2 * q := by ring
          omega
      have htot_ge : MinW ≤ C.sum w := by
        rw [hsum_vtx C, hbit_tight]
        have hsplit1 : (∑ z' : Fin d → Bool, ∑ t : Fin m, ∑ s : Fin q,
            ((if eV (.swA z' t s) ∈ C then W else 0) + (if eV (.swB z' t s) ∈ C then W else 0))) =
            (∑ t : Fin m, ∑ s : Fin q, ((if eV (.swA zC t s) ∈ C then W else 0) + (if eV (.swB zC t s) ∈ C then W else 0))) +
            ((Finset.univ : Finset (Fin d → Bool)).erase zC).sum (fun z' =>
              ∑ t : Fin m, ∑ s : Fin q, ((if eV (.swA z' t s) ∈ C then W else 0) + (if eV (.swB z' t s) ∈ C then W else 0))) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ zC)).symm
        have hsplit2 : (∑ z' : Fin d → Bool, ∑ t : Fin m, if eV (.swC z' t) ∈ C then W else 0) =
            (∑ t : Fin m, if eV (.swC zC t) ∈ C then W else 0) +
            ((Finset.univ : Finset (Fin d → Bool)).erase zC).sum (fun z' =>
              ∑ t : Fin m, if eV (.swC z' t) ∈ C then W else 0) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ zC)).symm
        have hsum_t : m * (q * W + n) ≤
            (∑ t : Fin m, ∑ s : Fin q, ((if eV (.swA zC t s) ∈ C then W else 0) + (if eV (.swB zC t s) ∈ C then W else 0))) +
            (∑ t : Fin m, if eV (.swC zC t) ∈ C then W else 0) +
            (∑ t : Fin m, ∑ i : Fin n, ∑ j : Fin n, if eV (.board t i j) ∈ C then 1 else 0) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          calc
            m * (q * W + n) = ∑ _t : Fin m, (q * W + n) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            _ ≤ _ := Finset.sum_le_sum (fun t _ => hboard_decomp t)
        rw [hsplit1, hsplit2]
        have hMin : MinW = 2 * d * B + (2 ^ d - 1) * m * (2 * q) * W + (2 ^ d - 1) * m * odd * W + m * (q * W + n) := by
          simp only [MinW]; ring
        omega
      refine ⟨htot_ge, ?_⟩
      intro heq_min
      let T : Fin m → Finset (Fin q) := fun t =>
        (Finset.univ : Finset (Fin q)).filter (fun s => eV (.swA zC t s) ∈ C)
      refine ⟨zC, T, ?_⟩
      have hsplit1 : (∑ z' : Fin d → Bool, ∑ t : Fin m, ∑ s : Fin q,
          ((if eV (.swA z' t s) ∈ C then W else 0) + (if eV (.swB z' t s) ∈ C then W else 0))) =
          (∑ t : Fin m, ∑ s : Fin q, ((if eV (.swA zC t s) ∈ C then W else 0) + (if eV (.swB zC t s) ∈ C then W else 0))) +
          ((Finset.univ : Finset (Fin d → Bool)).erase zC).sum (fun z' =>
            ∑ t : Fin m, ∑ s : Fin q, ((if eV (.swA z' t s) ∈ C then W else 0) + (if eV (.swB z' t s) ∈ C then W else 0))) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ zC)).symm
      have hsplit2 : (∑ z' : Fin d → Bool, ∑ t : Fin m, if eV (.swC z' t) ∈ C then W else 0) =
          (∑ t : Fin m, if eV (.swC zC t) ∈ C then W else 0) +
          ((Finset.univ : Finset (Fin d → Bool)).erase zC).sum (fun z' =>
            ∑ t : Fin m, if eV (.swC z' t) ∈ C then W else 0) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ zC)).symm
      rw [hsum_vtx C, hbit_tight, hsplit1, hsplit2] at heq_min
      have hMin : MinW = 2 * d * B + (2 ^ d - 1) * m * (2 * q) * W + (2 ^ d - 1) * m * odd * W + m * (q * W + n) := by
        simp only [MinW]; ring
      have hsum_t_eq : (∑ t : Fin m,
          ((∑ s : Fin q, ((if eV (.swA zC t s) ∈ C then W else 0) + (if eV (.swB zC t s) ∈ C then W else 0))) +
            (if eV (.swC zC t) ∈ C then W else 0) +
            (∑ i : Fin n, ∑ j : Fin n, if eV (.board t i j) ∈ C then 1 else 0))) = m * (q * W + n) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hge := Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => hboard_decomp t)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          Finset.sum_add_distrib, Finset.sum_add_distrib] at hge
        rw [hMin] at heq_min
        omega
      have ht_exact : ∀ t : Fin m,
          (∑ s : Fin q, ((if eV (.swA zC t s) ∈ C then W else 0) + (if eV (.swB zC t s) ∈ C then W else 0))) +
            (if eV (.swC zC t) ∈ C then W else 0) +
            (∑ i : Fin n, ∑ j : Fin n, if eV (.board t i j) ∈ C then 1 else 0) = q * W + n := by
        intro t
        by_contra hne
        have hgt : q * W + n < (∑ s : Fin q, ((if eV (.swA zC t s) ∈ C then W else 0) + (if eV (.swB zC t s) ∈ C then W else 0))) +
            (if eV (.swC zC t) ∈ C then W else 0) +
            (∑ i : Fin n, ∑ j : Fin n, if eV (.board t i j) ∈ C then 1 else 0) :=
          Nat.lt_of_le_of_ne (hboard_decomp t) (Ne.symm hne)
        have hlt := Finset.sum_lt_sum (fun t' _ => hboard_decomp t') ⟨t, Finset.mem_univ t, hgt⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
        omega
      have hsw_cnt : ∀ t : Fin m,
          (∑ s : Fin q, ((if eV (.swA zC t s) ∈ C then W else 0) + (if eV (.swB zC t s) ∈ C then W else 0))) = q * W ∧
          (if eV (.swC zC t) ∈ C then W else 0) = 0 ∧
          (∑ i : Fin n, ∑ j : Fin n, if eV (.board t i j) ∈ C then 1 else 0) = n := by
        intro t
        have hge_sw : ∀ s : Fin q,
            W ≤ (if eV (.swA zC t s) ∈ C then W else 0) + (if eV (.swB zC t s) ∈ C then W else 0) := by
          intro s
          rcases hCad (.swA zC t s) (.swB zC t s) (Or.inr (Or.inl ⟨zC, t, s, Or.inl ⟨rfl, rfl⟩⟩)) with hA | hB
          · simp [hA]
          · simp [hB]
        have hsum_sw_ge : q * W ≤ ∑ s : Fin q, ((if eV (.swA zC t s) ∈ C then W else 0) + (if eV (.swB zC t s) ∈ C then W else 0)) := by
          calc q * W = ∑ _s : Fin q, W := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            _ ≤ _ := Finset.sum_le_sum (fun s _ => hge_sw s)
        have hht := ht_exact t
        have hsw_eq : (∑ s : Fin q, ((if eV (.swA zC t s) ∈ C then W else 0) + (if eV (.swB zC t s) ∈ C then W else 0))) = q * W := by
          by_contra hne
          have hmod : ∃ s : Fin q, 2 * W ≤ (if eV (.swA zC t s) ∈ C then W else 0) + (if eV (.swB zC t s) ∈ C then W else 0) := by
            by_contra hall; push Not at hall
            have heach : ∀ s : Fin q, (if eV (.swA zC t s) ∈ C then W else 0) + (if eV (.swB zC t s) ∈ C then W else 0) = W := by
              intro s
              have h1 := hge_sw s; have h2 := hall s
              by_cases hA : eV (.swA zC t s) ∈ C <;> by_cases hB : eV (.swB zC t s) ∈ C <;>
                simp only [hA, hB, ite_true, ite_false] at h1 h2 ⊢ <;> omega
            have hs : (∑ s : Fin q, ((if eV (.swA zC t s) ∈ C then W else 0) + (if eV (.swB zC t s) ∈ C then W else 0))) = q * W := by
              rw [Finset.sum_congr rfl (fun s _ => heach s), Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            exact hne hs
          rcases hmod with ⟨s0, hs0⟩
          have hbig : q * W + W ≤ ∑ s : Fin q, ((if eV (.swA zC t s) ∈ C then W else 0) + (if eV (.swB zC t s) ∈ C then W else 0)) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s0)]
            have hrest : (q - 1) * W ≤ ((Finset.univ : Finset (Fin q)).erase s0).sum (fun s =>
                (if eV (.swA zC t s) ∈ C then W else 0) + (if eV (.swB zC t s) ∈ C then W else 0)) := by
              calc
                (q - 1) * W = ((Finset.univ : Finset (Fin q)).erase s0).sum (fun _ => W) := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s0), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
                _ ≤ _ := Finset.sum_le_sum (fun s _ => hge_sw s)
            have hqpos : 1 ≤ q := by have := s0.isLt; omega
            have hqmul : (q - 1) * W + 2 * W = q * W + W := by
              have hq1 : q = (q - 1) + 1 := by omega
              conv_rhs => rw [hq1]
              ring
            omega
          have hWn : n < W := by
            have hm1 : 1 ≤ m := by have := t.isLt; omega
            have : n ≤ m * n := Nat.le_mul_of_pos_left n hm1
            omega
          omega
        have hC0 : (if eV (.swC zC t) ∈ C then W else 0) = 0 := by
          by_contra hne
          have hW : (if eV (.swC zC t) ∈ C then W else 0) = W := by
            by_cases h : eV (.swC zC t) ∈ C
            · rw [if_pos h]
            · rw [if_neg h] at hne; exact False.elim (hne rfl)
          have hWn : n < W := by
            have hm1 : 1 ≤ m := by have := t.isLt; omega
            have : n ≤ m * n := Nat.le_mul_of_pos_left n hm1
            omega
          omega
        exact ⟨hsw_eq, hC0, by omega⟩
      intro t i j
      set σt := balAct (Q zC t) (balCubePerm (T t))
      have hsw_ex : ∀ s : Fin q, (eV (.swA zC t s) ∈ C ↔ eV (.swB zC t s) ∉ C) := by
        intro s
        have h1 := (hsw_cnt t).1
        have hge_sw : ∀ s' : Fin q,
            W ≤ (if eV (.swA zC t s') ∈ C then W else 0) + (if eV (.swB zC t s') ∈ C then W else 0) := by
          intro s'
          rcases hCad (.swA zC t s') (.swB zC t s') (Or.inr (Or.inl ⟨zC, t, s', Or.inl ⟨rfl, rfl⟩⟩)) with hA | hB
          · simp [hA]
          · simp [hB]
        have heq_s : (if eV (.swA zC t s) ∈ C then W else 0) + (if eV (.swB zC t s) ∈ C then W else 0) = W := by
          by_contra hne
          have hgt : W < (if eV (.swA zC t s) ∈ C then W else 0) + (if eV (.swB zC t s) ∈ C then W else 0) :=
            Nat.lt_of_le_of_ne (hge_sw s) (Ne.symm hne)
          have hlt := Finset.sum_lt_sum (fun s' _ => hge_sw s') ⟨s, Finset.mem_univ s, hgt⟩
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
          omega
        have hW_pos : 0 < W := by simp only [W]; omega
        by_cases hA : eV (.swA zC t s) ∈ C <;> by_cases hB : eV (.swB zC t s) ∈ C <;>
          simp only [hA, hB, ite_true, ite_false] at heq_s ⊢ <;> first | omega | tauto
      have hC_not : eV (.swC zC t) ∉ C := by
        intro hm
        have h0 := (hsw_cnt t).2.1
        simp only [hm, ite_true] at h0
        omega
      have hsub_graph : ∀ i' : Fin n, eV (.board t i' (σt i')) ∈ C := by
        intro i'
        set u := (balRow (Q zC t)).symm i'
        have hu_eq : balRow (Q zC t) u = i' := (balRow (Q zC t)).apply_symm_apply i'
        have hσu : σt i' = balCol (Q zC t) (balCubePerm (T t) u) := by
          simp only [σt, balAct, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, u]
        rw [hσu, ← hu_eq]
        by_cases h1 : u.val < q
        · set s : Fin q := ⟨u.val, h1⟩
          have hu_s : u = ⟨s.val, by omega⟩ := Fin.ext rfl
          by_cases hA : eV (.swA zC t s) ∈ C
          · have hB : eV (.swB zC t s) ∉ C := (hsw_ex s).mp hA
            have hsT : s ∈ T t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩
            have hcb : balCubePerm (T t) u = ⟨q + s.val, by omega⟩ := by
              rw [hu_s, balCubePerm_lt (T t) s, if_pos hsT]
            rw [hcb, hu_s]
            exact (hCad (.swB zC t s) _ (Or.inr (Or.inl ⟨zC, t, s, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩))).resolve_left hB
          · have hsT : s ∉ T t := fun hm => hA (Finset.mem_filter.mp hm).2
            have hcb : balCubePerm (T t) u = ⟨s.val, by omega⟩ := by
              rw [hu_s, balCubePerm_lt (T t) s, if_neg hsT]
            rw [hcb, hu_s]
            exact (hCad (.swA zC t s) _ (Or.inr (Or.inl ⟨zC, t, s, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩))).resolve_left hA
        · by_cases h2 : u.val < 2 * q
          · set s : Fin q := ⟨u.val - q, by omega⟩
            have hu_s : u = ⟨q + s.val, by omega⟩ := Fin.ext (by dsimp only [s]; omega)
            by_cases hA : eV (.swA zC t s) ∈ C
            · have hB : eV (.swB zC t s) ∉ C := (hsw_ex s).mp hA
              have hsT : s ∈ T t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩
              have hcb : balCubePerm (T t) u = ⟨s.val, by omega⟩ := by
                rw [hu_s, balCubePerm_mid (T t) s, if_pos hsT]
              rw [hcb, hu_s]
              exact (hCad (.swB zC t s) _ (Or.inr (Or.inl ⟨zC, t, s, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))⟩))).resolve_left hB
            · have hsT : s ∉ T t := fun hm => hA (Finset.mem_filter.mp hm).2
              have hcb : balCubePerm (T t) u = ⟨q + s.val, by omega⟩ := by
                rw [hu_s, balCubePerm_mid (T t) s, if_neg hsT]
              rw [hcb, hu_s]
              exact (hCad (.swA zC t s) _ (Or.inr (Or.inl ⟨zC, t, s, Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩))).resolve_left hA
          · have hodd : n % 2 = 1 := by have := u.isLt; omega
            have hu_2q : u = ⟨2 * q, by omega⟩ := Fin.ext (by dsimp only; have := u.isLt; omega)
            have hcb : balCubePerm (T t) u = ⟨2 * q, by omega⟩ := by
              rw [hu_2q]; exact balCubePerm_last (T t) hodd
            rw [hcb, hu_2q]
            exact (hCad (.swC zC t) _ (Or.inr (Or.inr ⟨hodd, zC, t, Or.inl ⟨rfl, rfl⟩⟩))).resolve_left hC_not
      set BoardC := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => eV (.board t e.1 e.2) ∈ C)
      set Grσ := (Finset.univ : Finset (Fin n)).image (fun i' => (i', σt i'))
      have hGr_sub : Grσ ⊆ BoardC := by
        intro e he
        simp only [Grσ, Finset.mem_image, Finset.mem_univ, true_and] at he
        rcases he with ⟨i', rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub_graph i'⟩
      have hBoardC_card : BoardC.card = n := by
        have h1 := (hsw_cnt t).2.2
        have hprod : (∑ i : Fin n, ∑ j : Fin n, if eV (.board t i j) ∈ C then 1 else 0) =
            (Finset.univ : Finset (Fin n × Fin n)).sum (fun e => if eV (.board t e.1 e.2) ∈ C then 1 else 0) :=
          (Fintype.sum_prod_type (fun e : Fin n × Fin n => if eV (.board t e.1 e.2) ∈ C then 1 else 0)).symm
        rw [hprod, ← Finset.card_filter] at h1
        exact h1
      have hGr_card : Grσ.card = n := by
        rw [Finset.card_image_of_injective _ (fun x1 x2 h => congrArg Prod.fst h),
          Finset.card_univ, Fintype.card_fin]
      have hEq : Grσ = BoardC := Finset.eq_of_subset_of_card_le hGr_sub (by omega)
      have hmem_iff : (i, j) ∈ BoardC ↔ (i, j) ∈ Grσ := by rw [hEq]
      simp only [BoardC, Grσ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq, p] at hmem_iff
      constructor
      · intro hm; rcases hmem_iff.mp hm with ⟨i', rfl, rfl⟩; rfl
      · intro heq; exact hmem_iff.mpr ⟨i, rfl, heq⟩
    · have hgt : 2 * d * B < ∑ r : Fin d, ((if eV (.del r) ∈ C then 2 * B else 0) +
          (if eV (.partS r) ∈ C then B else 0) + (if eV (.partN r) ∈ C then B else 0)) :=
        Nat.lt_of_le_of_ne hbit_sum (Ne.symm hbit_tight)
      have hex_r : ∃ r : Fin d, 2 * B + B ≤ (if eV (.del r) ∈ C then 2 * B else 0) +
          (if eV (.partS r) ∈ C then B else 0) + (if eV (.partN r) ∈ C then B else 0) := by
        by_contra hall; push Not at hall
        have heach : ∀ r : Fin d, (if eV (.del r) ∈ C then 2 * B else 0) +
            (if eV (.partS r) ∈ C then B else 0) + (if eV (.partN r) ∈ C then B else 0) = 2 * B := by
          intro r
          have h1 := hbit_ge r; have h2 := hall r
          by_cases hd : eV (.del r) ∈ C <;> by_cases hS : eV (.partS r) ∈ C <;>
            by_cases hN : eV (.partN r) ∈ C <;>
            simp only [hd, hS, hN, ite_true, ite_false] at h1 h2 ⊢ <;> omega
        have hs : (∑ r : Fin d, ((if eV (.del r) ∈ C then 2 * B else 0) +
            (if eV (.partS r) ∈ C then B else 0) + (if eV (.partN r) ∈ C then B else 0))) = 2 * d * B := by
          rw [Finset.sum_congr rfl (fun r _ => heach r), Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]; ring
        omega
      rcases hex_r with ⟨r0, hr0⟩
      have hge_extra : 2 * d * B + B ≤ ∑ r : Fin d, ((if eV (.del r) ∈ C then 2 * B else 0) +
          (if eV (.partS r) ∈ C then B else 0) + (if eV (.partN r) ∈ C then B else 0)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0)]
        have hrest : (d - 1) * (2 * B) ≤ ((Finset.univ : Finset (Fin d)).erase r0).sum (fun r =>
            (if eV (.del r) ∈ C then 2 * B else 0) + (if eV (.partS r) ∈ C then B else 0) +
            (if eV (.partN r) ∈ C then B else 0)) := by
          calc
            (d - 1) * (2 * B) = ((Finset.univ : Finset (Fin d)).erase r0).sum (fun _ => 2 * B) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r0), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            _ ≤ _ := Finset.sum_le_sum (fun r _ => hbit_ge r)
        have hd1 : 1 ≤ d := by have := r0.isLt; omega
        have hdmul : (d - 1) * (2 * B) + (2 * B + B) = 2 * d * B + B := by
          cases d with | zero => omega | succ k => simp; ring
        omega
      have hB_big : MinW < 2 * d * B + B := by
        have h1 : (2 ^ d - 1) * m * (2 * q + odd) * W + m * q * W + m * n < B := by
          have h2q : 2 * q + odd ≤ 2 * q + 1 := by omega
          have hmul1 : (2 ^ d - 1) * m * (2 * q + odd) * W + m * q * W ≤ 2 ^ d * m * (2 * q + 1) * W := by
            have hpow_ge : 1 ≤ 2 ^ d := Nat.one_le_two_pow
            have hle1 : (2 ^ d - 1) * m * (2 * q + odd) * W ≤ (2 ^ d - 1) * m * (2 * q + 1) * W :=
              Nat.mul_le_mul_right W (Nat.mul_le_mul_left _ h2q)
            have hle2 : m * q * W ≤ m * (2 * q + 1) * W :=
              Nat.mul_le_mul_right W (Nat.mul_le_mul_left m (by omega))
            have hadd : (2 ^ d - 1) * m * (2 * q + 1) * W + m * (2 * q + 1) * W = 2 ^ d * m * (2 * q + 1) * W := by
              cases h2d : 2 ^ d with | zero => omega | succ k => simp; ring
            omega
          have hmn : m * n ≤ m * n ^ 2 := by
            apply Nat.mul_le_mul_left m
            cases n with | zero => simp | succ k => rw [sq]; exact Nat.le_mul_self _
          omega
        simp only [MinW]
        omega
      have hstrict : MinW < C.sum w := by
        rw [hsum_vtx C]
        omega
      exact ⟨le_of_lt hstrict, fun h => False.elim (Nat.ne_of_gt hstrict h)⟩
  refine ⟨N, G, w, p, D, S, hD_card, hw_pos, hG_lt, hp_inj, hp_notD, hG_bip, ?_, ?_⟩
  · intro C ⟨hCcov, hCmin⟩
    obtain ⟨hge, hchar⟩ := hcov_lb C hCcov
    have hle : C.sum w ≤ MinW := by
      have h0 := hCmin (buildC (fun _ => false) (fun _ => ∅)) (hbuild_cov _ _)
      rwa [hbuild_wt] at h0
    obtain ⟨z, T, hread⟩ := hchar (Nat.le_antisymm hle hge)
    exact ⟨fun t => balAct (Q z t) (balCubePerm (T t)), hread⟩
  · intro σ
    obtain ⟨z, hz⟩ := hQ_cov σ
    have hexT : ∀ t : Fin m, ∃ Tt : Finset (Fin q), balAct (Q z t) (balCubePerm Tt) = σ t := by
      intro t
      have hm := hz t
      simp only [balCubeSet, Finset.mem_image, Finset.mem_univ, true_and] at hm
      exact hm
    choose T hT using hexT
    set C0 := buildC z T
    have hC0_sel : (∀ e ∈ G, e.1 ∈ C0 ∨ e.2 ∈ C0) ∧
        ∀ E : Finset (Fin N), (∀ e ∈ G, e.1 ∈ E ∨ e.2 ∈ E) → C0.sum w ≤ E.sum w := by
      refine ⟨hbuild_cov z T, fun E hE => ?_⟩
      rw [hbuild_wt]
      exact (hcov_lb E hE).1
    have hC0_read : ∀ t i j, p (t, i, j) ∈ C0 ↔ σ t i = j := by
      intro t i j
      simp only [C0, p, hmem_buildC, hT t]
    exact Finset.card_pos.mpr ⟨C0 ∩ D, mem_cfilter.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, C0, hC0_sel, rfl, hC0_read⟩⟩

lemma bernoulli_pow (δ : ℝ) (hδ : 0 ≤ δ) (R : Nat) :
    1 + (R : ℝ) * δ ≤ (1 + δ) ^ R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [pow_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg R) hδ]

lemma main_core (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ n₀ K : Nat, 0 < K ∧ ∀ n m : Nat, n₀ ≤ n → 0 < m →
      let available := fun (simple : Bool) (b r d : Nat) =>
        ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
          (p : Fin m × (Fin n × Fin n) → Fin N) (D S I O : Finset (Fin N)),
          D.card = d ∧
          (simple = true → I = ∅ ∧ O = ∅ ∧ (∀ v, 0 < w v) ∧ (∀ e ∈ G, e.1 < e.2) ∧
            Function.Injective p ∧ ∀ z, p z ∉ D) ∧
          (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
          let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
          let sel := fun (C : Finset (Fin N)) =>
            cov C ∧ (∀ E : Finset (Fin N), cov E → C.sum w ≤ E.sum w) ∧ I ⊆ C ∧ Disjoint O C
          let reads := fun (C : Finset (Fin N)) (σ : Fin m → Equiv.Perm (Fin n)) =>
            ∀ t i j, p (t, i, j) ∈ C ↔ σ t i = j
          let pats := cfilter (fun Z => ∃ C, sel C ∧ C ∩ D = Z) D.powerset
          r = pats.card ∧ (∀ C, sel C → ∃ σ, reads C σ) ∧ ∀ σ : Fin m → Equiv.Perm (Fin n),
            b ≤ (cfilter (fun Z => ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ) pats).card
      (∀ b r d : Nat, 0 < b → available false b r d →
        (b : ℝ) * ((Real.sqrt 2 - ε) * (n.factorial : ℝ)) ^ m ≤
          (2 : ℝ) ^ (m * (n / 2)) * (r : ℝ)) ∧
      (K * (Nat.log2 (n + 1) + 1) ≤ m → ∃ d r : Nat, available true 1 r d ∧
        (2 : ℝ) ^ (d + m * (n / 2)) ≤ ((Real.sqrt 2 + ε) * (n.factorial : ℝ)) ^ m) := by
  obtain ⟨N1, hN1_100, hN1⟩ := single_board_hit_pair ε hε hε1
  have hW_tendsto := Metric.tendsto_atTop.mp Wbal_asymp (ε / 2) (by positivity)
  obtain ⟨N2, hN2⟩ := hW_tendsto
  set δ : ℝ := (Real.sqrt 2 + ε) / (Real.sqrt 2 + ε / 2) - 1
  have hsq2_pos : 0 < Real.sqrt 2 := by positivity
  have hδ_pos : 0 < δ := by
    simp only [δ]
    rw [sub_pos, one_lt_div (by linarith)]
    linarith
  set R : Nat := Nat.ceil (16 / δ) + 1
  have hR_pos : 0 < R := Nat.succ_pos _
  have h16_le : (16 : ℝ) ≤ (1 + δ) ^ R := by
    have h1 := bernoulli_pow δ (le_of_lt hδ_pos) R
    have hR_ge : 16 / δ ≤ (R : ℝ) := by
      have hc := Nat.le_ceil (16 / δ)
      have hRr : (R : ℝ) = (Nat.ceil (16 / δ) : ℝ) + 1 := by push_cast [R]; ring
      linarith
    have hmul : 16 ≤ (R : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hR_ge
    linarith
  set K : Nat := 2 * R * (Nat.log2 (8 * R) + 4)
  have hK_pos : 0 < K := by
    have : 1 ≤ R := hR_pos
    have : 1 ≤ Nat.log2 (8 * R) + 4 := by omega
    positivity
  refine ⟨max N1 (max N2 100), K, hK_pos, ?_⟩
  intro n m hn hm available
  have hnN1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN2 : N2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn100 : 100 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  constructor
  · intro b r d hb hav
    rcases hav with ⟨N, G, w, p, D, S, I, O, _, _, hBip, hr_eq, hSound, hCov⟩
    set cov : Finset (Fin N) → Prop := fun C => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    set sel : Finset (Fin N) → Prop := fun C =>
      cov C ∧ (∀ E : Finset (Fin N), cov E → C.sum w ≤ E.sum w) ∧ I ⊆ C ∧ Disjoint O C
    set reads : Finset (Fin N) → (Fin m → Equiv.Perm (Fin n)) → Prop :=
      fun C σ => ∀ t i j, p (t, i, j) ∈ C ↔ σ t i = j
    set pats := cfilter (fun Z => ∃ C, sel C ∧ C ∩ D = Z) D.powerset
    let Pt : Fin m → Finset (Fin n × Fin n) :=
      fun t => (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => p (t, e) ∈ S \ D)
    have hex_h : ∀ t : Fin m, ∃ h : Nat,
        (Real.sqrt 2 - ε) * (n.factorial : ℝ) *
          (((n / 2).choose ((n / 2) / 2) : ℝ) / (2 : ℝ) ^ (n / 2)) ≤
        (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ =>
          let hits := (Finset.univ.filter (fun i : Fin n => (i, σ i) ∈ Pt t)).card
          hits = h ∨ hits = h + 1)).card : ℝ) :=
      fun t => hN1 n hnN1 (Pt t)
    choose ht hht using hex_h
    let Ht : Fin m → Finset (Equiv.Perm (Fin n)) := fun t =>
      (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ =>
        let hits := (Finset.univ.filter (fun i : Fin n => (i, σ i) ∈ Pt t)).card
        hits = ht t ∨ hits = ht t + 1)
    set H : Finset (Fin m → Equiv.Perm (Fin n)) :=
      (Finset.univ : Finset (Fin m → Equiv.Perm (Fin n))).filter (fun σ => ∀ t : Fin m, σ t ∈ Ht t)
    have hH_card : H.card = ∏ t : Fin m, (Ht t).card := by
      have heq : H = Fintype.piFinset Ht := by
        ext σ; simp [H, Fintype.mem_piFinset]
      rw [heq, Fintype.card_piFinset]
    have hfib_le : ∀ Z ∈ pats,
        (cfilter (fun σ : Fin m → Equiv.Perm (Fin n) =>
          ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ) H).card ≤
        ((n / 2).choose ((n / 2) / 2)) ^ m := by
      intro Z hZ
      have hZD : Z ⊆ D := Finset.mem_powerset.mp (mem_cfilter.mp hZ).1
      let Proj : Fin m → Finset (Equiv.Perm (Fin n)) := fun t =>
        (cfilter (fun σ : Equiv.Perm (Fin n) =>
          ∃ C, sel C ∧ C ∩ D = Z ∧ ∀ i j, p (t, i, j) ∈ C ↔ σ i = j) Finset.univ).filter
          (fun σ =>
            let hits := (Finset.univ.filter (fun i : Fin n => (i, σ i) ∈ Pt t)).card
            hits = ht t ∨ hits = ht t + 1)
      have hsub : cfilter (fun σ : Fin m → Equiv.Perm (Fin n) =>
          ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ) H ⊆ Fintype.piFinset Proj := by
        intro σ hσ
        rcases mem_cfilter.mp hσ with ⟨hσH, C, hCsel, hCZ, hCread⟩
        rw [Fintype.mem_piFinset]
        intro t
        have hσHt : σ t ∈ Ht t := (Finset.mem_filter.mp hσH).2 t
        have hhits := (Finset.mem_filter.mp hσHt).2
        refine Finset.mem_filter.mpr ⟨mem_cfilter.mpr ⟨Finset.mem_univ _, C, hCsel, hCZ, hCread t⟩, hhits⟩
      calc
        (cfilter (fun σ : Fin m → Equiv.Perm (Fin n) =>
            ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ) H).card
          ≤ (Fintype.piFinset Proj).card := Finset.card_le_card hsub
        _ = ∏ t : Fin m, (Proj t).card := Fintype.card_piFinset Proj
        _ ≤ ∏ _t : Fin m, (n / 2).choose ((n / 2) / 2) :=
            Finset.prod_le_prod
              (fun t _ => fiber_board_hit_pair_le G w p D S I O hBip hSound Z hZD t (ht t))
        _ = ((n / 2).choose ((n / 2) / 2)) ^ m := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hdouble : b * H.card ≤ r * ((n / 2).choose ((n / 2) / 2)) ^ m := by
      have h1 : b * H.card ≤ H.sum (fun σ =>
          (cfilter (fun Z => ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ) pats).card) := by
        calc
          b * H.card = H.sum (fun _ => b) := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
          _ ≤ _ := Finset.sum_le_sum (fun σ _ => hCov σ)
      have h2 : H.sum (fun σ => (cfilter (fun Z => ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ) pats).card) =
          pats.sum (fun Z => (cfilter (fun σ => ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ) H).card) := by
        have hl : ∀ σ ∈ H, (cfilter (fun Z => ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ) pats).card =
            pats.sum (fun Z => @ite _ (∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ) (Classical.propDecidable _) 1 0) := by
          intro σ _
          unfold cfilter
          rw [← @Finset.card_filter _ _ (fun Z => Classical.propDecidable _)]
        have hr : ∀ Z ∈ pats, (cfilter (fun σ => ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ) H).card =
            H.sum (fun σ => @ite _ (∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ) (Classical.propDecidable _) 1 0) := by
          intro Z _
          unfold cfilter
          rw [← @Finset.card_filter _ _ (fun σ => Classical.propDecidable _)]
        rw [Finset.sum_congr rfl hl, Finset.sum_comm, Finset.sum_congr rfl hr]
      have h3 : pats.sum (fun Z => (cfilter (fun σ => ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ) H).card) ≤
          r * ((n / 2).choose ((n / 2) / 2)) ^ m := by
        calc
          _ ≤ pats.sum (fun _ => ((n / 2).choose ((n / 2) / 2)) ^ m) :=
            Finset.sum_le_sum hfib_le
          _ = r * ((n / 2).choose ((n / 2) / 2)) ^ m := by
            rw [Finset.sum_const, smul_eq_mul, ← hr_eq]
      exact Nat.le_trans h1 (h2 ▸ h3)
    have hsq2_gt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hH_lb : (((Real.sqrt 2 - ε) * (n.factorial : ℝ)) *
        (((n / 2).choose ((n / 2) / 2) : ℝ) / (2 : ℝ) ^ (n / 2))) ^ m ≤ (H.card : ℝ) := by
      rw [hH_card, Nat.cast_prod]
      have hprod_le_r : ∀ (s : Finset (Fin m)) (f g : Fin m → ℝ),
          (∀ t ∈ s, 0 ≤ f t) → (∀ t ∈ s, f t ≤ g t) → ∏ t ∈ s, f t ≤ ∏ t ∈ s, g t := by
        intro s f g
        induction s using Finset.induction with
        | empty => intro _ _; simp
        | insert a s ha ih =>
          intro hf hfg
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
            (ih (fun t ht => hf t (Finset.mem_insert_of_mem ht)) (fun t ht => hfg t (Finset.mem_insert_of_mem ht)))
            (Finset.prod_nonneg (fun t ht => hf t (Finset.mem_insert_of_mem ht)))
            (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))
      calc
        _ = ∏ _t : Fin m, ((Real.sqrt 2 - ε) * (n.factorial : ℝ) *
            (((n / 2).choose ((n / 2) / 2) : ℝ) / (2 : ℝ) ^ (n / 2))) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ t : Fin m, ((Ht t).card : ℝ) :=
          hprod_le_r Finset.univ _ _ (fun _ _ => by have hpos : 0 < Real.sqrt 2 - ε := (by linarith); positivity)
            (fun t _ => hht t)
    have hdouble_r : (b : ℝ) * (H.card : ℝ) ≤ (r : ℝ) * (((n / 2).choose ((n / 2) / 2) : ℝ) ^ m) := by
      exact_mod_cast hdouble
    have hch_pos : (0 : ℝ) < (((n / 2).choose ((n / 2) / 2) : ℝ) ^ m) := by
      have : 0 < (n / 2).choose ((n / 2) / 2) := Nat.choose_pos (Nat.div_le_self _ 2)
      positivity
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (m * (n / 2)) := by positivity
    have hcomb : (b : ℝ) * ((Real.sqrt 2 - ε) * (n.factorial : ℝ)) ^ m *
        ((((n / 2).choose ((n / 2) / 2) : ℝ) ^ m) / (2 : ℝ) ^ (m * (n / 2))) ≤
        (r : ℝ) * (((n / 2).choose ((n / 2) / 2) : ℝ) ^ m) := by
      have hpow : (((Real.sqrt 2 - ε) * (n.factorial : ℝ)) *
          (((n / 2).choose ((n / 2) / 2) : ℝ) / (2 : ℝ) ^ (n / 2))) ^ m =
          ((Real.sqrt 2 - ε) * (n.factorial : ℝ)) ^ m *
          ((((n / 2).choose ((n / 2) / 2) : ℝ) ^ m) / (2 : ℝ) ^ (m * (n / 2))) := by
        rw [mul_pow, div_pow, ← pow_mul, mul_comm (n / 2) m]
      rw [hpow] at hH_lb
      have hmul := mul_le_mul_of_nonneg_left hH_lb (Nat.cast_nonneg b)
      linarith
    have hmul2 := mul_le_mul_of_nonneg_right hcomb (le_of_lt h2_pos)
    have hl : (b : ℝ) * ((Real.sqrt 2 - ε) * (n.factorial : ℝ)) ^ m *
        ((((n / 2).choose ((n / 2) / 2) : ℝ) ^ m) / (2 : ℝ) ^ (m * (n / 2))) * (2 : ℝ) ^ (m * (n / 2)) =
        ((b : ℝ) * ((Real.sqrt 2 - ε) * (n.factorial : ℝ)) ^ m) * (((n / 2).choose ((n / 2) / 2) : ℝ) ^ m) := by
      field_simp [ne_of_gt h2_pos]
    have hr : (r : ℝ) * (((n / 2).choose ((n / 2) / 2) : ℝ) ^ m) * (2 : ℝ) ^ (m * (n / 2)) =
        ((2 : ℝ) ^ (m * (n / 2)) * (r : ℝ)) * (((n / 2).choose ((n / 2) / 2) : ℝ) ^ m) := by ring
    rw [hl, hr] at hmul2
    exact le_of_mul_le_mul_right hmul2 hch_pos
  · intro hm_ge
    obtain ⟨b1, hb1_pos, hcardG1, hcovG1⟩ := bal_b_cover n
    have hW1_pos : 0 < Wbal n := by
      unfold Wbal
      exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
        (Nat.choose_pos (Nat.div_le_self _ 2))
    let Sprod : (Fin m → BalGrp n) → Finset (Fin m → Equiv.Perm (Fin n)) :=
      fun Gvec => Fintype.piFinset (fun t => balCubeSet (Gvec t))
    have hcard_prod : Fintype.card (Fin m → BalGrp n) = b1 ^ m * (Wbal n) ^ m := by
      rw [Fintype.card_fun, Fintype.card_fin, hcardG1, Nat.mul_pow]
    have hcov_prod : ∀ σ : Fin m → Equiv.Perm (Fin n),
        b1 ^ m ≤ ((Finset.univ : Finset (Fin m → BalGrp n)).filter (fun Gvec => σ ∈ Sprod Gvec)).card := by
      intro σ
      have heq : (Finset.univ : Finset (Fin m → BalGrp n)).filter (fun Gvec => σ ∈ Sprod Gvec) =
          Fintype.piFinset (fun t => (Finset.univ : Finset (BalGrp n)).filter (fun g => σ t ∈ balCubeSet g)) := by
        ext Gvec
        simp [Sprod, Fintype.mem_piFinset]
      rw [heq, Fintype.card_piFinset]
      calc
        b1 ^ m = ∏ _t : Fin m, b1 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ t : Fin m, ((Finset.univ : Finset (BalGrp n)).filter (fun g => σ t ∈ balCubeSet g)).card :=
          Finset.prod_le_prod (fun t _ => hcovG1 (σ t))
    set logN := Nat.log2 (n + 1) + 1
    set mult := m * n * logN + 1
    set L := mult * (Wbal n) ^ m
    have hL_pos : 0 < L := Nat.mul_pos (by omega) (Nat.pow_pos hW1_pos)
    have hL_cover : (Fintype.card (Fin m → Equiv.Perm (Fin n)) : ℝ) *
        Real.exp (- (L : ℝ) / (((Wbal n) ^ m : Nat) : ℝ)) < 1 := by
      have hcardU : Fintype.card (Fin m → Equiv.Perm (Fin n)) = (n.factorial) ^ m := by
        rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
      rw [hcardU]
      have hfact_le : n.factorial ≤ 2 ^ (n * logN) := by
        have h1 : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
        have h2 : n ≤ 2 ^ logN := by
          have hlog : n + 1 < 2 ^ logN := Nat.lt_log2_self
          omega
        calc
          n.factorial ≤ n ^ n := h1
          _ ≤ (2 ^ logN) ^ n := Nat.pow_le_pow_left h2 n
          _ = 2 ^ (n * logN) := by rw [← Nat.pow_mul, Nat.mul_comm]
      have hU_le : (((n.factorial) ^ m : Nat) : ℝ) ≤ (2 : ℝ) ^ (m * n * logN) := by
        have hnat : (n.factorial) ^ m ≤ 2 ^ (m * n * logN) := by
          calc
            (n.factorial) ^ m ≤ (2 ^ (n * logN)) ^ m := Nat.pow_le_pow_left hfact_le m
            _ = 2 ^ (m * n * logN) := by rw [← Nat.pow_mul]; congr 1; ring
        exact_mod_cast hnat
      have hratio : - (L : ℝ) / (((Wbal n) ^ m : Nat) : ℝ) = - (mult : ℝ) := by
        have hne : (((Wbal n) ^ m : Nat) : ℝ) ≠ 0 := by positivity
        simp only [L]
        push_cast
        field_simp [hne]
      rw [hratio]
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp_le : Real.exp (- (mult : ℝ)) ≤ (1 / 2 : ℝ) ^ mult := by
        rw [Real.exp_neg, show (mult : ℝ) = ((mult : Nat) : ℝ) * 1 by ring, Real.exp_nat_mul]
        rw [one_div, inv_pow]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) he2 mult)
      calc
        (((n.factorial) ^ m : Nat) : ℝ) * Real.exp (- (mult : ℝ))
          ≤ (2 : ℝ) ^ (m * n * logN) * (1 / 2 : ℝ) ^ mult :=
            mul_le_mul hU_le hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
        _ = 1 / 2 := by
            simp only [mult, pow_succ, one_div, inv_pow]
            have hne : (2 : ℝ) ^ (m * n * logN) ≠ 0 := by positivity
            field_simp [hne]
        _ < 1 := by norm_num
    obtain ⟨fL, hfL⟩ := greedy_set_cover Sprod (b1 ^ m) ((Wbal n) ^ m)
      (Nat.pow_pos hb1_pos) (Nat.pow_pos hW1_pos) hcard_prod hcov_prod L hL_cover
    set d := Nat.log2 L + 1
    have hL_lt_2d : L < 2 ^ d := Nat.lt_log2_self
    have h2d_le : 2 ^ d ≤ 2 * L := by
      have h1 : 2 ^ Nat.log2 L ≤ L := Nat.log2_self_le (Nat.ne_of_gt hL_pos)
      simp only [d, Nat.pow_succ]
      omega
    let eD : (Fin d → Bool) ≃ Fin (2 ^ d) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])
    let Q : (Fin d → Bool) → Fin m → BalGrp n := fun z =>
      if hlt : (eD z).val < L then fL ⟨(eD z).val, hlt⟩ else fL ⟨0, hL_pos⟩
    have hQ_cov : ∀ σ : Fin m → Equiv.Perm (Fin n), ∃ z : Fin d → Bool, ∀ t : Fin m, σ t ∈ balCubeSet (Q z t) := by
      intro σ
      obtain ⟨k, hk⟩ := hfL σ
      set z := eD.symm ⟨k.val, Nat.lt_trans k.isLt hL_lt_2d⟩
      refine ⟨z, ?_⟩
      have hez : (eD z).val = k.val := by simp [z]
      have hQz : Q z = fL k := by
        simp only [Q, hez, dif_pos k.isLt]
      rw [hQz]
      simpa [Sprod, Fintype.mem_piFinset] using hk
    obtain ⟨N, G, w, p, D, S, hD_card, hw_pos, hG_lt, hp_inj, hp_notD, hG_bip, hSound, hCov⟩ :=
      build_graph_from_cubes Q hQ_cov
    let cov : Finset (Fin N) → Prop := fun C => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    let sel : Finset (Fin N) → Prop := fun C =>
      cov C ∧ (∀ E : Finset (Fin N), cov E → C.sum w ≤ E.sum w) ∧ (∅ : Finset (Fin N)) ⊆ C ∧ Disjoint (∅ : Finset (Fin N)) C
    let pats := cfilter (fun Z => ∃ C, sel C ∧ C ∩ D = Z) D.powerset
    refine ⟨d, pats.card, ?_, ?_⟩
    · refine ⟨N, G, w, p, D, S, ∅, ∅, hD_card, fun _ => ⟨rfl, rfl, hw_pos, hG_lt, hp_inj, hp_notD⟩,
        hG_bip, rfl, ?_, ?_⟩
      · intro C ⟨h1, h2, _, _⟩
        exact hSound C ⟨h1, h2⟩
      · intro σ
        have h1 := hCov σ
        have hfeq : cfilter (fun Z => ∃ C, sel C ∧ C ∩ D = Z ∧ ∀ t i j, p (t, i, j) ∈ C ↔ σ t i = j) pats =
            cfilter (fun Z => ∃ C, (cov C ∧ ∀ E : Finset (Fin N), cov E → C.sum w ≤ E.sum w) ∧
              C ∩ D = Z ∧ ∀ t i j, p (t, i, j) ∈ C ↔ σ t i = j) D.powerset := by
          ext Z
          simp only [pats, mem_cfilter, sel, Finset.empty_subset, Finset.disjoint_empty_left, true_and, and_true]
          constructor
          · rintro ⟨⟨hZD, _⟩, C, hC, hCZ, hCr⟩; exact ⟨hZD, C, hC, hCZ, hCr⟩
          · rintro ⟨hZD, C, hC, hCZ, hCr⟩; exact ⟨⟨hZD, C, hC, hCZ⟩, C, hC, hCZ, hCr⟩
        rw [hfeq]
        exact h1
    · have hW_ub : (2 : ℝ) ^ (n / 2) * (Wbal n : ℝ) ≤ (Real.sqrt 2 + ε / 2) * (n.factorial : ℝ) := by
        have hdist := hN2 n hnN2
        rw [Real.dist_eq] at hdist
        have hle := (abs_sub_le_iff.mp (le_of_lt hdist)).1
        have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
        exact (div_le_iff₀ hfac_pos).mp (by linarith)
      have hfactor_le : (2 * mult : ℝ) ≤ (1 + δ) ^ m := by
        have hmult_le : 2 * mult ≤ 4 * m * 4 ^ logN := by
          have hn_le : n ≤ 2 ^ logN := by
            have hlog : n + 1 < 2 ^ logN := Nat.lt_log2_self
            omega
          have hlog_le : logN ≤ 2 ^ logN := by
            exact Nat.le_of_lt Nat.lt_two_pow_self
          have hprod : n * logN ≤ 4 ^ logN := by
            have h4 : 4 ^ logN = 2 ^ logN * 2 ^ logN := by rw [← Nat.mul_pow]
            rw [h4]
            exact Nat.mul_le_mul hn_le hlog_le
          have h1 : m * n * logN ≤ m * 4 ^ logN := by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left m hprod
          have h4pos : 1 ≤ 4 ^ logN := Nat.one_le_pow _ _ (by decide)
          have h2 : 1 ≤ m * 4 ^ logN := Nat.mul_pos hm h4pos
          have h4eq : 4 * m * 4 ^ logN = 2 * (m * 4 ^ logN) + 2 * (m * 4 ^ logN) := by ring
          simp only [mult]
          omega
        set a := R * logN
        set b := m - a
        have ha_le : a ≤ m := by
          have hK_ge : 2 * R ≤ K := by
            simp only [K]
            have : 1 ≤ Nat.log2 (8 * R) + 4 := by omega
            calc 2 * R = 2 * R * 1 := (Nat.mul_one _).symm
              _ ≤ 2 * R * (Nat.log2 (8 * R) + 4) := Nat.mul_le_mul_left _ this
          have : a ≤ K * logN := Nat.mul_le_mul_right logN (by omega)
          omega
        have hm_split : m = a + b := by omega
        have hb_ge1 : m ≤ 2 * b := by
          have hK_ge : 2 * R ≤ K := by
            simp only [K]
            have : 1 ≤ Nat.log2 (8 * R) + 4 := by omega
            calc 2 * R = 2 * R * 1 := (Nat.mul_one _).symm
              _ ≤ 2 * R * (Nat.log2 (8 * R) + 4) := Nat.mul_le_mul_left _ this
          have h2a : 2 * a ≤ K * logN := by
            have : 2 * a = (2 * R) * logN := by simp only [a]; ring
            rw [this]
            exact Nat.mul_le_mul_right logN hK_ge
          omega
        have hb_ge2 : R * (Nat.log2 (8 * R) + 3) ≤ b := by
          have hlog1 : 1 ≤ logN := by omega
          have h1 : K * logN = (2 * R * (Nat.log2 (8 * R) + 4)) * logN := rfl
          have h2 : R * (Nat.log2 (8 * R) + 3) + a ≤ K * logN := by
            have hstep : R * (Nat.log2 (8 * R) + 3) ≤ R * (Nat.log2 (8 * R) + 3) * logN :=
              Nat.le_mul_of_pos_right _ hlog1
            have hadd : R * (Nat.log2 (8 * R) + 3) * logN + R * logN =
                R * (Nat.log2 (8 * R) + 4) * logN := by ring
            have hle : R * (Nat.log2 (8 * R) + 4) * logN ≤ 2 * R * (Nat.log2 (8 * R) + 4) * logN := by
              have : R * (Nat.log2 (8 * R) + 4) ≤ 2 * R * (Nat.log2 (8 * R) + 4) := by
                have := Nat.mul_le_mul_right (Nat.log2 (8 * R) + 4) (by omega : R ≤ 2 * R)
                exact this
              exact Nat.mul_le_mul_right logN this
            simp only [a, K] at *
            omega
          omega
        set t := b / R
        have ht_ge : Nat.log2 (8 * R) + 3 ≤ t := (Nat.le_div_iff_mul_le hR_pos).mpr (by rw [Nat.mul_comm]; exact hb_ge2)
        have h4m_le : 4 * m ≤ 16 ^ t := by
          have hm_bd : 4 * m ≤ 8 * R * (t + 1) := by
            have hb_lt : b < R * (t + 1) := by
              have hdm : b % R + R * t = b := by simpa [t] using Nat.mod_add_div b R
              have hml := Nat.mod_lt b hR_pos
              have hexp : R * (t + 1) = R * t + R := by ring
              omega
            have h8 : 8 * (R * (t + 1)) = 8 * R * (t + 1) := by ring
            omega
          have h8R : 8 * R ≤ 2 ^ t := by
            have h1 : 8 * R < 2 ^ (Nat.log2 (8 * R) + 1) := Nat.lt_log2_self
            have h2 : 2 ^ (Nat.log2 (8 * R) + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have ht1 : t + 1 ≤ 2 ^ t := by
            have h1 := Nat.lt_two_pow_self (n := t)
            omega
          have h4t : 2 ^ t * 2 ^ t ≤ 16 ^ t := by
            rw [← Nat.mul_pow]
            exact Nat.pow_le_pow_left (by decide) t
          calc
            4 * m ≤ 8 * R * (t + 1) := hm_bd
            _ ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul h8R ht1
            _ ≤ 16 ^ t := h4t
        have hpow_a : (4 : ℝ) ^ logN ≤ (1 + δ) ^ a := by
          have h1 : (4 : ℝ) ≤ (1 + δ) ^ R := le_trans (by norm_num) h16_le
          calc
            (4 : ℝ) ^ logN ≤ ((1 + δ) ^ R) ^ logN := pow_le_pow_left₀ (by norm_num) h1 logN
            _ = (1 + δ) ^ a := by rw [← pow_mul]
        have hpow_b : (16 : ℝ) ^ t ≤ (1 + δ) ^ b := by
          have htb : R * t ≤ b := Nat.mul_div_le b R
          calc
            (16 : ℝ) ^ t ≤ ((1 + δ) ^ R) ^ t := pow_le_pow_left₀ (by norm_num) h16_le t
            _ = (1 + δ) ^ (R * t) := (pow_mul _ R t).symm
            _ ≤ (1 + δ) ^ b := pow_le_pow_right₀ (by linarith) htb
        calc
          (2 * mult : ℝ) ≤ (4 * m * 4 ^ logN : Nat) := by exact_mod_cast hmult_le
          _ = ((4 * m : Nat) : ℝ) * (4 : ℝ) ^ logN := by push_cast; ring
          _ ≤ (16 : ℝ) ^ t * (4 : ℝ) ^ logN := mul_le_mul_of_nonneg_right (by exact_mod_cast h4m_le) (by positivity)
          _ ≤ (1 + δ) ^ b * (1 + δ) ^ a := mul_le_mul hpow_b hpow_a (by positivity) (by positivity)
          _ = (1 + δ) ^ m := by rw [← pow_add, Nat.add_comm b a, ← hm_split]
      have h2d_r : (2 : ℝ) ^ d ≤ (2 * mult : ℝ) * (Wbal n : ℝ) ^ m := by
        have hnat : 2 ^ d ≤ (2 * mult) * (Wbal n) ^ m := by
          simpa [L, Nat.mul_assoc] using h2d_le
        exact_mod_cast hnat
      have h1d : (1 + δ) * (Real.sqrt 2 + ε / 2) = Real.sqrt 2 + ε := by
        simp only [δ]
        have hne : Real.sqrt 2 + ε / 2 ≠ 0 := by positivity
        field_simp [hne]
        ring
      calc
        (2 : ℝ) ^ (d + m * (n / 2))
          = (2 : ℝ) ^ d * ((2 : ℝ) ^ (n / 2)) ^ m := by rw [pow_add, ← pow_mul, mul_comm (n / 2) m]
        _ ≤ ((2 * mult : ℝ) * (Wbal n : ℝ) ^ m) * ((2 : ℝ) ^ (n / 2)) ^ m :=
            mul_le_mul_of_nonneg_right h2d_r (by positivity)
        _ = (2 * mult : ℝ) * ((2 : ℝ) ^ (n / 2) * (Wbal n : ℝ)) ^ m := by rw [mul_assoc, ← mul_pow, mul_comm (Wbal n : ℝ)]
        _ ≤ (1 + δ) ^ m * ((Real.sqrt 2 + ε / 2) * (n.factorial : ℝ)) ^ m :=
            mul_le_mul hfactor_le (pow_le_pow_left₀ (by positivity) hW_ub m) (by positivity) (by positivity)
        _ = (((1 + δ) * (Real.sqrt 2 + ε / 2)) * (n.factorial : ℝ)) ^ m := by
            rw [← mul_pow, mul_assoc]
        _ = ((Real.sqrt 2 + ε) * (n.factorial : ℝ)) ^ m := by rw [h1d]

lemma filter_eq_cfilter {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    s.filter p = cfilter p s := by
  ext x; simp [mem_cfilter]

lemma main :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ n₀ K : Nat, 0 < K ∧ ∀ n m : Nat, n₀ ≤ n → 0 < m →
      let V := Fin n
      let available := fun (simple : Bool) (b r d : Nat) =>
        ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
          (p : Fin m × (V × V) → Fin N) (D S I O : Finset (Fin N)),
          D.card = d ∧
          (simple = true → I = ∅ ∧ O = ∅ ∧ (∀ v, 0 < w v) ∧ (∀ e ∈ G, e.1 < e.2) ∧
            Function.Injective p ∧ ∀ z, p z ∉ D) ∧
          (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
          let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
          let sel := fun (C : Finset (Fin N)) =>
            cov C ∧ (∀ E, cov E → C.sum w ≤ E.sum w) ∧ I ⊆ C ∧ Disjoint O C
          let reads := fun (C : Finset (Fin N)) (σ : Fin m → Equiv.Perm V) =>
            ∀ t i j, p (t,i,j) ∈ C ↔ σ t i = j
          let pats := D.powerset.filter (fun Z => ∃ C, sel C ∧ C ∩ D = Z)
          r = pats.card ∧ (∀ C, sel C → ∃ σ, reads C σ) ∧ ∀ σ : Fin m → Equiv.Perm V,
            b ≤ (pats.filter (fun Z => ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ)).card
      (∀ b r d : Nat, 0 < b → available false b r d →
        (b : ℝ) * ((Real.sqrt 2 - ε) * (n.factorial : ℝ))^m ≤
          (2 : ℝ)^(m*(n/2)) * (r : ℝ)) ∧
      (K*(Nat.log2 (n+1)+1) ≤ m → ∃ d r : Nat, available true 1 r d ∧
        (2 : ℝ)^(d + m*(n/2)) ≤ ((Real.sqrt 2 + ε) * (n.factorial : ℝ))^m) := by
  intro ε hε hε1
  obtain ⟨n₀, K, hK, hcore⟩ := main_core ε hε hε1
  refine ⟨n₀, K, hK, ?_⟩
  intro n m hn hm V available
  obtain ⟨h1, h2⟩ := hcore n m hn hm
  constructor
  · intro b r d hb hav
    apply h1 b r d hb
    rcases hav with ⟨N, G, w, p, D, S, I, O, hD, hsim, hbip, hr, hsd, hcv⟩
    have hmin : ∀ A B : Finset (Fin N),
        @min (Finset (Fin N)) (@Finset.instMin (Fin N) (fun a b => Classical.propDecidable (a = b))) A B =
        @min (Finset (Fin N)) (@Finset.instMin (Fin N) (instDecidableEqFin N)) A B :=
      fun A B => by
        have hd : (fun a b : Fin N => Classical.propDecidable (a = b)) = instDecidableEqFin N :=
          Subsingleton.elim _ _
        rw [hd]
    refine ⟨N, G, w, p, D, S, I, O, hD, hsim, hbip, ?_, hsd, ?_⟩
    · simpa only [filter_eq_cfilter, hmin] using hr
    · intro σ
      simpa only [filter_eq_cfilter, hmin] using hcv σ
  · intro hmk
    obtain ⟨d, r, hav, hbd⟩ := h2 hmk
    refine ⟨d, r, ?_, hbd⟩
    rcases hav with ⟨N, G, w, p, D, S, I, O, hD, hsim, hbip, hr, hsd, hcv⟩
    have hmin : ∀ A B : Finset (Fin N),
        @min (Finset (Fin N)) (@Finset.instMin (Fin N) (fun a b => Classical.propDecidable (a = b))) A B =
        @min (Finset (Fin N)) (@Finset.instMin (Fin N) (instDecidableEqFin N)) A B :=
      fun A B => by
        have hd : (fun a b : Fin N => Classical.propDecidable (a = b)) = instDecidableEqFin N :=
          Subsingleton.elim _ _
        rw [hd]
    refine ⟨N, G, w, p, D, S, I, O, hD, hsim, hbip, ?_, hsd, ?_⟩
    · simpa only [filter_eq_cfilter, hmin] using hr
    · intro σ
      simpa only [filter_eq_cfilter, hmin] using hcv σ

end PEqualNP.Outside.L_pcx_548_aux

theorem PEqualNP.Outside.L_pcx_548 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ ε : ℝ, 0 < ε → ε < 1 → ∃ n₀ K : Nat, 0 < K ∧ ∀ n m : Nat, n₀ ≤ n → 0 < m →
  let V := Fin n
  let available := fun (simple : Bool) (b r d : Nat) =>
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : Fin m × (V × V) → Fin N) (D S I O : Finset (Fin N)),
      D.card = d ∧
      (simple = true → I = ∅ ∧ O = ∅ ∧ (∀ v, 0 < w v) ∧ (∀ e ∈ G, e.1 < e.2) ∧
        Function.Injective p ∧ ∀ z, p z ∉ D) ∧
      (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      let sel := fun (C : Finset (Fin N)) =>
        cov C ∧ (∀ E, cov E → C.sum w ≤ E.sum w) ∧ I ⊆ C ∧ Disjoint O C
      let reads := fun (C : Finset (Fin N)) (σ : Fin m → Equiv.Perm V) =>
        ∀ t i j, p (t,i,j) ∈ C ↔ σ t i = j
      let pats := D.powerset.filter (fun Z => ∃ C, sel C ∧ C ∩ D = Z)
      r = pats.card ∧ (∀ C, sel C → ∃ σ, reads C σ) ∧ ∀ σ : Fin m → Equiv.Perm V,
        b ≤ (pats.filter (fun Z => ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ)).card
  (∀ b r d : Nat, 0 < b → available false b r d →
    (b : ℝ) * ((Real.sqrt 2 - ε) * (n.factorial : ℝ))^m ≤
      (2 : ℝ)^(m*(n/2)) * (r : ℝ)) ∧
  (K*(Nat.log2 (n+1)+1) ≤ m → ∃ d r : Nat, available true 1 r d ∧
    (2 : ℝ)^(d + m*(n/2)) ≤ ((Real.sqrt 2 + ε) * (n.factorial : ℝ))^m) := by
  exact PEqualNP.Outside.L_pcx_548_aux.main
