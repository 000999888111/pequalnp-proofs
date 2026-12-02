import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7350

def step {R : Type} [CommRing R] (s : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of (fun r c => if r.val = 0 then (if c.val = 0 then 0 else 1) else (if c.val = 0 then 1 else s))

lemma elementary {R : Type} [CommRing R] (h2 : (2 : R) = 0) :
    (∀ s : R, Matrix.det (step s) = 1) ∧ step (0 : R) * step 0 = 1 ∧
    step (1 : R) * step 1 + step 1 + 1 = 0 ∧
    (∀ s x y : R, s * s = s →
      y ^ 2 + y * (x + s * y) + (x + s * y) ^ 2 = x ^ 2 + x * y + y ^ 2) := by
  have h11 : (1 : R) + 1 = 0 := by simpa only [one_add_one_eq_two] using h2
  have hadd (x : R) : x + x = 0 := by linear_combination x * h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    simp [step, Matrix.det_fin_two]
    linear_combination -h11
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [step, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [step, Matrix.mul_apply, Fin.sum_univ_two, h11, h2]
  · intro s x y hs
    linear_combination y ^ 2 * hs + (s * y ^ 2 + s * x * y) * h2

lemma det_add_one_of_det_eq_one {R : Type*} [CommRing R]
    (h2 : (2 : R) = 0) (H : Matrix (Fin 2) (Fin 2) R)
    (hH : H.det = 1) :
    (H + 1).det = H 0 0 + H 1 1 := by
  rw [Matrix.det_fin_two] at hH
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply,
    Fin.reduceEq, if_true, if_false, add_zero]
  linear_combination hH + h2

lemma mul_add_trace_one_of_det_eq_one {R : Type*} [CommRing R]
    (h2 : (2 : R) = 0) (H : Matrix (Fin 2) (Fin 2) R)
    (hH : H.det = 1) :
    (H + 1) * (H + ((H 0 0 + H 1 1) + 1) • 1) =
      (H 0 0 + H 1 1) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [Matrix.det_fin_two] at hH
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  · linear_combination hH +
      (H 0 0 ^ 2 + H 0 0 + 1 + H 0 1 * H 1 0) * h2
  · linear_combination
      (H 0 0 * H 0 1 + H 0 1 * H 1 1 + H 0 1) * h2
  · linear_combination
      (H 0 0 * H 1 0 + H 1 1 * H 1 0 + H 1 0) * h2
  · linear_combination hH +
      (H 1 1 ^ 2 + H 1 1 + 1 + H 0 1 * H 1 0) * h2

lemma scalar_adjugate_of_det_eq_one {R : Type*} [CommRing R]
    (h2 : (2 : R) = 0) (H : Matrix (Fin 2) (Fin 2) R)
    (hH : H.det = 1) (x y u0 u1 : R)
    (hx : x + H 0 0 * x + H 0 1 * y = u0)
    (hy : y + H 1 0 * x + H 1 1 * y = u1) :
    (H 0 0 + H 1 1) * x = (H 1 1 + 1) * u0 + H 0 1 * u1 ∧
    (H 0 0 + H 1 1) * y = H 1 0 * u0 + (H 0 0 + 1) * u1 := by
  rw [Matrix.det_fin_two] at hH
  rw [← hx, ← hy]
  constructor
  · linear_combination -x * hH -
      (x * (H 0 1 * H 1 0 + 1) + H 0 1 * y * (H 1 1 + 1)) * h2
  · linear_combination -y * hH -
      (y * (H 0 1 * H 1 0 + 1) + H 1 0 * x * (H 0 0 + 1)) * h2

def hol {R : Type} [CommRing R] (z : ℕ → R) (a b : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  (List.range (b - a)).foldl (fun M j => step (z (a + j)) * M) 1

lemma hol_self {R : Type} [CommRing R] (z : ℕ → R) (a : ℕ) : hol z a a = 1 := by
  simp [hol]

lemma hol_succ {R : Type} [CommRing R] (z : ℕ → R) {a m : ℕ} (h : a ≤ m) :
    hol z a (m + 1) = step (z m) * hol z a m := by
  have hn : m + 1 - a = (m - a) + 1 := by omega
  have ha : a + (m - a) = m := by omega
  simp [hol, hn, List.range_succ, List.foldl_append, ha]

lemma step_mul_zero {R : Type} [CommRing R] (s : R) (M : Matrix (Fin 2) (Fin 2) R) (c : Fin 2) :
    (step s * M) 0 c = M 1 c := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, step]

lemma step_mul_one {R : Type} [CommRing R] (s : R) (M : Matrix (Fin 2) (Fin 2) R) (c : Fin 2) :
    (step s * M) 1 c = M 0 c + s * M 1 c := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, step]

lemma hol_recurrence {R : Type} [CommRing R] (h2 : (2 : R) = 0) (z v : ℕ → R) (m : ℕ) :
    (v m + hol z 0 m 0 0 * v 0 + hol z 0 m 0 1 * v 1 =
      ∑ j ∈ Finset.range m, hol z (j + 1) m 0 1 * (v j + z j * v (j + 1) + v (j + 2))) ∧
    (v (m + 1) + hol z 0 m 1 0 * v 0 + hol z 0 m 1 1 * v 1 =
      ∑ j ∈ Finset.range m, hol z (j + 1) m 1 1 * (v j + z j * v (j + 1) + v (j + 2))) := by
  have hadd (x : R) : x + x = 0 := by linear_combination x * h2
  induction m with
  | zero => simp [hol, hadd]
  | succ m ih =>
      have hs (i : Fin 2) :
          (∑ j ∈ Finset.range (m + 1), hol z (j + 1) (m + 1) i 1 * (v j + z j * v (j + 1) + v (j + 2))) =
          (∑ j ∈ Finset.range m, (step (z m) * hol z (j + 1) m) i 1 * (v j + z j * v (j + 1) + v (j + 2))) +
            (1 : Matrix (Fin 2) (Fin 2) R) i 1 * (v m + z m * v (m + 1) + v (m + 2)) := by
        rw [Finset.sum_range_succ, hol_self]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [hol_succ z (show j + 1 ≤ m by
          have := Finset.mem_range.mp hj
          omega)]
      constructor
      · rw [hs 0, hol_succ z (Nat.zero_le m)]
        simpa [step_mul_zero] using ih.2
      · rw [hs 1, hol_succ z (Nat.zero_le m)]
        simp only [step_mul_one, Matrix.one_apply_eq, one_mul]
        simp_rw [add_mul]
        rw [Finset.sum_add_distrib]
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, ← ih.1, ← ih.2]
        ring_nf
        all_goals simp [h2]

lemma det_hol {R : Type} [CommRing R] (h2 : (2 : R) = 0) (z : ℕ → R) (m : ℕ) :
    (hol z 0 m).det = 1 := by
  induction m with
  | zero => simp [hol]
  | succ m ih =>
    rw [hol_succ z (Nat.zero_le m), Matrix.det_mul, (elementary h2).1, ih, mul_one]

end PEqualNP.Outside.L_lib_7350

open PEqualNP.Outside.L_lib_7350 in
theorem PEqualNP.Outside.L_lib_7350 : ∀ {R : Type} [CommRing R], (2 : R) = 0 → let e : R → R → R := fun a b => a ^ 2 + a * b + b ^ 2; let A : R → Matrix (Fin 2) (Fin 2) R := fun s => Matrix.of (fun r c : Fin 2 => if r.val = 0 then (if c.val = 0 then (0 : R) else 1) else (if c.val = 0 then 1 else s)); (∀ s : R, Matrix.det (A s) = 1) ∧ A 0 * A 0 = 1 ∧ A 1 * A 1 + A 1 + 1 = 0 ∧ (∀ s x y : R, s * s = s → e y (x + s * y) = e x y) ∧ (∀ (m : ℕ) (z v : ℕ → R), let hol : ℕ → ℕ → Matrix (Fin 2) (Fin 2) R := fun a b => (List.range (b - a)).foldl (fun M j => A (z (a + j)) * M) (1 : Matrix (Fin 2) (Fin 2) R); let H : Matrix (Fin 2) (Fin 2) R := hol 0 m; let trH : R := H 0 0 + H 1 1; let r : ℕ → R := fun j => v j + z j * v (j + 1) + v (j + 2); let u0 : R := (Finset.range m).sum (fun j => (hol (j + 1) m) 0 1 * r j); let u1 : R := (Finset.range m).sum (fun j => (hol (j + 1) m) 1 1 * r j); Matrix.det H = 1 ∧ Matrix.det (H + 1) = trH ∧ (H + 1) * (H + (trH + 1) • (1 : Matrix (Fin 2) (Fin 2) R)) = trH • (1 : Matrix (Fin 2) (Fin 2) R) ∧ v m + (H 0 0 * v 0 + H 0 1 * v 1) = u0 ∧ v (m + 1) + (H 1 0 * v 0 + H 1 1 * v 1) = u1 ∧ (v m = v 0 → v (m + 1) = v 1 → trH * v 0 = (H 1 1 + 1) * u0 + H 0 1 * u1 ∧ trH * v 1 = H 1 0 * u0 + (H 0 0 + 1) * u1)) := by
  intro R _ h2
  dsimp only
  have he := elementary h2
  refine ⟨he.1, he.2.1, he.2.2.1, he.2.2.2, ?_⟩
  intro m z v
  have hd := det_hol h2 z m
  have hr := hol_recurrence h2 z v m
  refine ⟨hd, det_add_one_of_det_eq_one h2 _ hd,
    mul_add_trace_one_of_det_eq_one h2 _ hd, ?_, ?_, ?_⟩
  · simpa only [hol, step, add_assoc] using hr.1
  · simpa only [hol, step, add_assoc] using hr.2
  · intro hv0 hv1
    apply scalar_adjugate_of_det_eq_one h2 (hol z 0 m) hd
    · simpa only [hol, step, hv0] using hr.1
    · simpa only [hol, step, hv1] using hr.2
