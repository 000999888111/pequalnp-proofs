import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139314

def A {α : Type} [Fintype α] (ν : α → ℚ) (g : α → Bool) : ℚ :=
  Finset.univ.sum (fun x => ν x * (if g x = true then (1 : ℚ) else 0))

theorem A_nonneg {α : Type} [Fintype α] (ν : α → ℚ) (g : α → Bool) (hν : ∀ x, 0 ≤ ν x) :
    0 ≤ A ν g :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (hν x) (by split_ifs <;> norm_num))

theorem A_le_one {α : Type} [Fintype α] (ν : α → ℚ) (g : α → Bool) (hν : ∀ x, 0 ≤ ν x)
    (h1 : Finset.univ.sum ν = 1) : A ν g ≤ 1 := by
  rw [← h1]
  apply Finset.sum_le_sum
  intro x _
  have := hν x
  split_ifs <;> nlinarith

theorem A_split {α : Type} [Fintype α] (ν : α → ℚ) (g h : α → Bool) :
    A ν g = A ν (fun x => h x && g x) + A ν (fun x => !h x && g x) := by
  unfold A
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases hh : h x <;> cases hg : g x <;> simp [hh, hg]

theorem A_mono {α : Type} [Fintype α] (ν : α → ℚ) (g h : α → Bool) (hν : ∀ x, 0 ≤ ν x) :
    A ν (fun x => h x && g x) ≤ A ν h := by
  apply Finset.sum_le_sum
  intro x _
  have := hν x
  cases hh : h x <;> cases hg : g x <;> simp [hh, hg, this]

theorem A_compl {α : Type} [Fintype α] (ν : α → ℚ) (g : α → Bool)
    (h1 : Finset.univ.sum ν = 1) : A ν g + A ν (fun x => !g x) = 1 := by
  unfold A
  rw [← Finset.sum_add_distrib]
  have hx : ∀ x, ν x * (if g x = true then (1 : ℚ) else 0) +
      ν x * (if (!g x) = true then (1 : ℚ) else 0) = ν x := by
    intro x
    cases hg : g x <;> simp [hg]
  rw [Finset.sum_congr rfl (fun x _ => hx x), h1]

theorem A_self {α : Type} [Fintype α] (ν : α → ℚ) (f : α → Bool) :
    A ν (fun x => f x && f x) = A ν f := by
  unfold A
  apply Finset.sum_congr rfl
  intro x _
  cases hf : f x <;> simp [hf]

theorem mean_eq {α : Type} [Fintype α] (μY μN : α → ℚ) (g : α → Bool) :
    Finset.univ.sum (fun x => (μY x + μN x) / 2 * (if g x = true then (1 : ℚ) else 0)) =
      (A μY g + A μN g) / 2 := by
  unfold A
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem key {α : Type} [Fintype α] (μY μN : α → ℚ) (f : α → Bool) (ε c : ℚ) (hc : 0 ≤ c)
    (hY : ∀ x, 0 ≤ μY x) (hN : ∀ x, 0 ≤ μN x)
    (hsY : Finset.univ.sum μY = 1) (hsN : Finset.univ.sum μN = 1)
    (hεY : A μY (fun x => !f x) ≤ ε) (hεN : A μN f ≤ ε) (hε1 : ε < 1) :
    (∀ x, 0 ≤ (μY x + μN x) / 2) ∧
    Finset.univ.sum (fun x => (μY x + μN x) / 2) = 1 ∧
    0 < (A μY (fun x => f x && f x) + A μN (fun x => f x && f x)) / 2 -
        (A μY f + A μN f) / 2 * ((A μY f + A μN f) / 2) ∧
    ∀ g : α → Bool, c * (|A μY g - A μN g| + 4 * ε) < 1 - ε ^ 2 →
      c * |(A μY (fun x => f x && g x) + A μN (fun x => f x && g x)) / 2 -
          (A μY f + A μN f) / 2 * ((A μY g + A μN g) / 2)| <
        (A μY (fun x => f x && f x) + A μN (fun x => f x && f x)) / 2 -
          (A μY f + A μN f) / 2 * ((A μY f + A μN f) / 2) := by

  have e1 := A_nonneg μY (fun x => !f x) hY
  have e2 := A_nonneg μN f hN
  have cY := A_compl μY f hsY
  rw [A_self, A_self]
  set η1 := A μY (fun x => !f x) with hη1
  set η2 := A μN f with hη2
  set pY := A μY f with hpY
  have hε0 : 0 ≤ ε := le_trans e1 hεY

  have hcovf : (1 - ε ^ 2) / 4 ≤ (pY + η2) / 2 - (pY + η2) / 2 * ((pY + η2) / 2) := by
    have hp : pY = 1 - η1 := by linarith
    rw [hp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hεY) (sub_nonneg.mpr hεN), mul_nonneg e1 e2,
      mul_nonneg (sub_nonneg.mpr hεY) e2, mul_nonneg e1 (sub_nonneg.mpr hεN)]
  refine ⟨fun x => by have := hY x; have := hN x; positivity, ?_, ?_, ?_⟩
  · rw [← Finset.sum_div, Finset.sum_add_distrib, hsY, hsN]; norm_num
  · have : 0 < 1 - ε ^ 2 := by nlinarith
    linarith
  · intro g hg
    have sY := A_split μY g f
    have d1 := A_nonneg μY (fun x => !f x && g x) hY
    have d1' := A_mono μY g (fun x => !f x) hY
    have d2 := A_nonneg μN (fun x => f x && g x) hN
    have d2' := A_mono μN g f hN
    have a0 := A_nonneg μY g hY
    have a1 := A_le_one μY g hY hsY
    have b0 := A_nonneg μN g hN
    have b1 := A_le_one μN g hN hsN
    set a := A μY g
    set b := A μN g
    set δ1 := A μY (fun x => !f x && g x)
    set δ2 := A μN (fun x => f x && g x)
    have hp : pY = 1 - η1 := by linarith

    have hcov : (A μY (fun x => f x && g x) + δ2) / 2 - (pY + η2) / 2 * ((a + b) / 2) =
        (a - b) / 4 + (δ2 - δ1) / 2 + (η1 - η2) * (a + b) / 4 := by
      rw [hp]; linarith [sY]
    rw [hcov]

    have hbound : |(a - b) / 4 + (δ2 - δ1) / 2 + (η1 - η2) * (a + b) / 4| ≤ |a - b| / 4 + ε := by
      have hab1 := le_abs_self (a - b)
      have hab2 := neg_abs_le (a - b)
      have m1 : (η1 - η2) * (a + b) ≤ 2 * ε := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hεY) (add_nonneg a0 b0), mul_nonneg e2 (add_nonneg a0 b0),
          mul_nonneg hε0 (by linarith : (0 : ℚ) ≤ 2 - a - b)]
      have m2 : -(2 * ε) ≤ (η1 - η2) * (a + b) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hεN) (add_nonneg a0 b0), mul_nonneg e1 (add_nonneg a0 b0),
          mul_nonneg hε0 (by linarith : (0 : ℚ) ≤ 2 - a - b)]
      rw [abs_le]
      constructor <;> linarith
    have step : c * |(a - b) / 4 + (δ2 - δ1) / 2 + (η1 - η2) * (a + b) / 4| ≤
        c * (|a - b| + 4 * ε) / 4 := by
      have := mul_le_mul_of_nonneg_left hbound hc
      linarith
    linarith

end PEqualNP.Outside.L_meta_139314

theorem PEqualNP.Outside.L_meta_139314 : (
  ∀ (v k : ℕ) (μY μN : (Fin (v * (v - 1) / 2) → Bool) → ℚ) (B : ℕ) (ε : ℚ)
      (f : (Fin (v * (v - 1) / 2) → Bool) → Bool),
    let N := v * (v - 1) / 2
    let clique := fun (x : Fin (v * (v - 1) / 2) → Bool) =>
      ∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S,
        (i : ℕ) < (j : ℕ) →
        (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true
    let acc := fun (ν : (Fin (v * (v - 1) / 2) → Bool) → ℚ)
        (g : (Fin (v * (v - 1) / 2) → Bool) → Bool) =>
      Finset.univ.sum (fun x => ν x * (if g x = true then (1 : ℚ) else 0))
    (∀ x, (f x = true ↔ clique x)) →
    (∀ x, 0 ≤ μY x) → (∀ x, 0 ≤ μN x) →
    Finset.univ.sum μY = 1 → Finset.univ.sum μN = 1 →
    acc μY (fun x => !f x) ≤ ε → acc μN f ≤ ε → ε < 1 →
    (∀ M : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 M → M.size ≤ B →
      ((4 * N + 3 : ℕ) : ℚ) *
        (abs (acc μY (fun x => M.eval (List.ofFn x)) -
              acc μN (fun x => M.eval (List.ofFn x))) + 4 * ε) < 1 - ε ^ 2) →
    let μ := fun x : Fin (v * (v - 1) / 2) → Bool => (μY x + μN x) / 2
    let mean := fun (g : (Fin (v * (v - 1) / 2) → Bool) → Bool) =>
      Finset.univ.sum (fun x => μ x * (if g x = true then (1 : ℚ) else 0))
    let cov := fun (g : (Fin (v * (v - 1) / 2) → Bool) → Bool) =>
      mean (fun x => f x && g x) - mean f * mean g
    (∀ x, 0 ≤ μ x) ∧ Finset.univ.sum μ = 1 ∧
    0 < cov f ∧ ∀ M : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 M → M.size ≤ B →
      ((4 * N + 3 : ℕ) : ℚ) * abs (cov (fun x => M.eval (List.ofFn x))) < cov f
  ) := by
  intro v k μY μN B ε f N clique acc hf hY hN hsY hsN hεY hεN hε1 hM μ mean cov
  obtain ⟨h1, h2, h3, h4⟩ := PEqualNP.Outside.L_meta_139314.key μY μN f ε
    ((4 * N + 3 : ℕ) : ℚ) (by positivity) hY hN hsY hsN hεY hεN hε1
  have hm : ∀ g, mean g = (PEqualNP.Outside.L_meta_139314.A μY g +
      PEqualNP.Outside.L_meta_139314.A μN g) / 2 :=
    fun g => PEqualNP.Outside.L_meta_139314.mean_eq μY μN g
  refine ⟨h1, h2, ?_, ?_⟩
  · show 0 < mean (fun x => f x && f x) - mean f * mean f
    rw [hm, hm]; exact h3
  · intro M hmono hsize
    show ((4 * N + 3 : ℕ) : ℚ) * |mean (fun x => f x && M.eval (List.ofFn x)) -
        mean f * mean (fun x => M.eval (List.ofFn x))| <
      mean (fun x => f x && f x) - mean f * mean f
    rw [hm, hm, hm, hm]
    exact h4 _ (hM M hmono hsize)
