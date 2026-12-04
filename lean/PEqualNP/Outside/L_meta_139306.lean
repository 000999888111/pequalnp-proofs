import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139306

theorem bool_le_true {a b : Bool} (h : a ≤ b) (ha : a = true) : b = true := by
  subst ha
  revert h
  cases b <;> decide

theorem ind_le {N : ℕ} {x y : Fin N → Bool} (hxy : x ≤ y) (i : Fin N) :
    (if x i = true then (1 : ℚ) else 0) ≤ (if y i = true then (1 : ℚ) else 0) := by
  by_cases hx : x i = true
  · simp [hx, bool_le_true (hxy i) hx]
  · simp only [hx, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> norm_num

theorem F_mono {N : ℕ} (f : (Fin N → Bool) → Bool) (hf : Monotone f) :
    Monotone (fun x : Fin N → Bool => if f x = true then (1 : ℚ) else 0) := by
  intro x y hxy
  by_cases hx : f x = true
  · simp [hx, bool_le_true (hf hxy) hx]
  · simp only [hx, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> norm_num

theorem H_mono {N : ℕ} (f : (Fin N → Bool) → Bool) (hf : Monotone f) :
    Monotone (fun x : Fin N → Bool => Finset.univ.sum (fun i : Fin N => if x i = true then (1 : ℚ) else 0)
      - (if f x = true then (1 : ℚ) else 0)) := by
  intro x y hxy
  have hsum : Finset.univ.sum (fun i : Fin N => if x i = true then (1 : ℚ) else 0)
      ≤ Finset.univ.sum (fun i : Fin N => if y i = true then (1 : ℚ) else 0) :=
    Finset.sum_le_sum (fun i _ => ind_le hxy i)
  by_cases hfx : f x = true
  · have hfy : f y = true := bool_le_true (hf hxy) hfx
    simp only [hfx, hfy, ↓reduceIte]
    linarith
  · by_cases hfy : f y = true
    · have hne : x ≠ y := fun h => hfx (h ▸ hfy)
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      have hxj : x j = false := by
        by_contra hc
        have h1 : x j = true := by simpa using hc
        exact hj (h1.trans (bool_le_true (hxy j) h1).symm)
      have hyj : y j = true := by
        by_contra hc
        have h1 : y j = false := by simpa using hc
        exact hj (hxj.trans h1.symm)
      have h1 := Finset.single_le_sum
        (f := fun i : Fin N => (if y i = true then (1 : ℚ) else 0) - (if x i = true then (1 : ℚ) else 0))
        (fun i _ => sub_nonneg.mpr (ind_le hxy i)) (Finset.mem_univ j)
      rw [Finset.sum_sub_distrib] at h1
      simp only [hxj, hyj, Bool.false_eq_true, ↓reduceIte] at h1
      simp only [hfx, hfy, Bool.false_eq_true, ↓reduceIte]
      linarith
    · simp only [hfx, hfy, Bool.false_eq_true, ↓reduceIte]
      linarith

end PEqualNP.Outside.L_meta_139306

open PEqualNP.Outside.L_meta_139306 in
theorem PEqualNP.Outside.L_meta_139306 :
    ∀ (N : ℕ) (μ : (Fin N → Bool) → ℚ) (f : (Fin N → Bool) → Bool),
      (∀ x : Fin N → Bool, 0 ≤ μ x) →
      (∀ g h : (Fin N → Bool) → ℚ, Monotone g → Monotone h →
        (Finset.univ.sum (fun x : Fin N → Bool => μ x * g x)) * (Finset.univ.sum (fun x : Fin N → Bool => μ x * h x))
          ≤ (Finset.univ.sum (fun x : Fin N → Bool => μ x)) * (Finset.univ.sum (fun x : Fin N → Bool => μ x * (g x * h x)))) →
      Monotone f →
      (Finset.univ.sum (fun x : Fin N → Bool => μ x)) * (Finset.univ.sum (fun x : Fin N → Bool => μ x * (if f x = true then (1 : ℚ) else 0)))
          - (Finset.univ.sum (fun x : Fin N → Bool => μ x * (if f x = true then (1 : ℚ) else 0))) * (Finset.univ.sum (fun x : Fin N → Bool => μ x * (if f x = true then (1 : ℚ) else 0)))
        ≤ Finset.univ.sum (fun i : Fin N =>
            (Finset.univ.sum (fun x : Fin N → Bool => μ x)) * (Finset.univ.sum (fun x : Fin N → Bool => μ x * (if f x = true ∧ x i = true then (1 : ℚ) else 0)))
            - (Finset.univ.sum (fun x : Fin N → Bool => μ x * (if f x = true then (1 : ℚ) else 0))) * (Finset.univ.sum (fun x : Fin N → Bool => μ x * (if x i = true then (1 : ℚ) else 0)))) := by
  intro N μ f hμ hcorr hf
  have key := hcorr _ _ (F_mono f hf) (H_mono f hf)
  have e1 : Finset.univ.sum (fun x : Fin N → Bool => μ x * (Finset.univ.sum (fun i : Fin N => if x i = true then (1 : ℚ) else 0)
        - (if f x = true then (1 : ℚ) else 0)))
      = Finset.univ.sum (fun i : Fin N => Finset.univ.sum (fun x : Fin N → Bool => μ x * (if x i = true then (1 : ℚ) else 0)))
        - Finset.univ.sum (fun x : Fin N → Bool => μ x * (if f x = true then (1 : ℚ) else 0)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_comm
  have pw : ∀ x : Fin N → Bool, μ x * ((if f x = true then (1 : ℚ) else 0)
        * (Finset.univ.sum (fun i : Fin N => if x i = true then (1 : ℚ) else 0) - (if f x = true then (1 : ℚ) else 0)))
      = Finset.univ.sum (fun i : Fin N => μ x * (if f x = true ∧ x i = true then (1 : ℚ) else 0))
        - μ x * (if f x = true then (1 : ℚ) else 0) := by
    intro x
    by_cases hfx : f x = true
    · simp only [hfx, true_and, ↓reduceIte, one_mul]
      rw [mul_sub, Finset.mul_sum]
    · simp only [hfx, false_and, Bool.false_eq_true, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero, sub_zero]
  have e2 : Finset.univ.sum (fun x : Fin N → Bool => μ x * ((if f x = true then (1 : ℚ) else 0)
        * (Finset.univ.sum (fun i : Fin N => if x i = true then (1 : ℚ) else 0) - (if f x = true then (1 : ℚ) else 0))))
      = Finset.univ.sum (fun i : Fin N => Finset.univ.sum (fun x : Fin N → Bool => μ x * (if f x = true ∧ x i = true then (1 : ℚ) else 0)))
        - Finset.univ.sum (fun x : Fin N → Bool => μ x * (if f x = true then (1 : ℚ) else 0)) := by
    rw [Finset.sum_congr rfl (fun x _ => pw x), Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_comm
  rw [e1, e2] at key
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  nlinarith [key]
