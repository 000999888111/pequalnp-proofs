import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139309 : (∀ (Ω : Type) [Fintype Ω] (μ : Ω → ℚ) (f g : Ω → Bool)
    (pieces : List (Bool × (Ω → Bool))) (B : ℚ),
  let mean := fun (h : Ω → Bool) =>
    Finset.univ.sum (fun x => μ x * (if h x = true then (1 : ℚ) else 0))
  let cov := fun (h : Ω → Bool) =>
    mean (fun x => f x && h x) - mean f * mean h
  (∀ x : Ω, (if g x = true then (1 : ℚ) else 0) =
    (pieces.map (fun p => (if p.1 = true then (-1 : ℚ) else 1) *
      (if p.2 x = true then (1 : ℚ) else 0))).sum) →
  (∀ p ∈ pieces, |cov p.2| ≤ B) →
  |cov g| ≤ (pieces.length : ℚ) * B) := by
  intro Ω _ μ f g pieces B mean cov hg hB
  have key : ∀ h : Ω → Bool, cov h = ∑ x, (μ x * ((if f x = true then (1 : ℚ) else 0) - mean f)) *
      (if h x = true then (1 : ℚ) else 0) := by
    intro h
    show mean (fun x => f x && h x) - mean f * mean h = _
    simp only [mean]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hf : f x = true <;> by_cases hh : h x = true <;> simp [hf, hh] <;> ring
  have swap : ∀ (W : Ω → ℚ) (L : List (Bool × (Ω → Bool))),
      ∑ x, W x * (L.map (fun p => (if p.1 = true then (-1 : ℚ) else 1) *
        (if p.2 x = true then (1 : ℚ) else 0))).sum =
      (L.map (fun p => (if p.1 = true then (-1 : ℚ) else 1) *
        ∑ x, W x * (if p.2 x = true then (1 : ℚ) else 0))).sum := by
    intro W L
    induction L with
    | nil => simp
    | cons p L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ih, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
  have bound : ∀ L : List (Bool × (Ω → Bool)), (∀ p ∈ L, |cov p.2| ≤ B) →
      |(L.map (fun p => (if p.1 = true then (-1 : ℚ) else 1) * cov p.2)).sum| ≤ (L.length : ℚ) * B := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons p L ih =>
      intro h
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
      have h1 : |(if p.1 = true then (-1 : ℚ) else 1) * cov p.2| ≤ B := by
        rw [abs_mul]
        have := h p (by simp)
        by_cases hp : p.1 = true <;> simp [hp, this]
      have h2 := ih (fun q hq => h q (by simp [hq]))
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ B + (L.length : ℚ) * B := add_le_add h1 h2
        _ = _ := by ring
  rw [key g]
  have e : ∑ x, (μ x * ((if f x = true then (1 : ℚ) else 0) - mean f)) * (if g x = true then (1 : ℚ) else 0) =
      ∑ x, (μ x * ((if f x = true then (1 : ℚ) else 0) - mean f)) *
        (pieces.map (fun p => (if p.1 = true then (-1 : ℚ) else 1) *
          (if p.2 x = true then (1 : ℚ) else 0))).sum :=
    Finset.sum_congr rfl (fun x _ => by rw [hg x])
  rw [e, swap]
  have e2 : pieces.map (fun p => (if p.1 = true then (-1 : ℚ) else 1) *
      ∑ x, (μ x * ((if f x = true then (1 : ℚ) else 0) - mean f)) * (if p.2 x = true then (1 : ℚ) else 0)) =
      pieces.map (fun p => (if p.1 = true then (-1 : ℚ) else 1) * cov p.2) := by
    apply List.map_congr_left
    intro p _
    rw [key p.2]
  rw [e2]
  exact bound pieces hB
