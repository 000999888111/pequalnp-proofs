import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_162

theorem pairSum (q : ℕ) (f g : Fin q → ℂ) :
    ∑ j, ∑ l, (if j = l then 0 else f j * g l) =
      (∑ j, f j) * (∑ l, g l) - ∑ j, f j * g j := by
  rw [Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∀ l, (if j = l then (0 : ℂ) else f j * g l) =
      f j * g l - (if j = l then f j * g l else 0) := by
    intro l
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun l _ => h l), Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp

theorem tripleSum (q : ℕ) (f g h : Fin q → ℂ) :
    ∑ j, ∑ l, ∑ m, (if j = l ∨ j = m ∨ l = m then 0 else f j * g l * h m) =
      (∑ j, f j) * (∑ j, g j) * (∑ j, h j) - (∑ j, f j * g j) * (∑ j, h j)
        - (∑ j, f j * h j) * (∑ j, g j) - (∑ j, f j) * (∑ j, g j * h j)
        + ∑ j, f j * g j * h j + ∑ j, f j * g j * h j := by
  have pt : ∀ j l m, (if j = l ∨ j = m ∨ l = m then (0 : ℂ) else f j * g l * h m) =
      f j * g l * h m - (if j = l then f j * g l * h m else 0)
        - (if j = m then f j * g l * h m else 0) - (if l = m then f j * g l * h m else 0)
        + (if l = m then (if j = l then f j * g l * h m else 0) else 0)
        + (if l = m then (if j = l then f j * g l * h m else 0) else 0) := by
    intro j l m
    by_cases h1 : j = l
    · subst h1
      by_cases h2 : j = m
      · subst h2
        simp
      · simp [h2]
    · by_cases h2 : j = m
      · subst h2
        have h3 : ¬ l = j := fun e => h1 e.symm
        simp [h1, h3]
      · by_cases h3 : l = m
        · subst h3
          simp [h1]
        · simp [h1, h2, h3]
  have s1 : ∑ j, ∑ l, ∑ m, f j * g l * h m = (∑ j, f j) * (∑ j, g j) * (∑ j, h j) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have s2 : ∑ j, ∑ l, ∑ m, (if j = l then f j * g l * h m else 0) =
      (∑ j, f j * g j) * (∑ j, h j) := by
    have e : ∀ j, ∑ l, ∑ m, (if j = l then f j * g l * h m else 0) = f j * g j * ∑ m, h m := by
      intro j
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [← Finset.mul_sum]
    simp only [e]
    rw [← Finset.sum_mul]
  have s3 : ∑ j, ∑ l, ∑ m, (if j = m then f j * g l * h m else 0) =
      (∑ j, f j * h j) * (∑ j, g j) := by
    have e : ∀ j, ∑ l, ∑ m, (if j = m then f j * g l * h m else 0) = f j * h j * ∑ l, g l := by
      intro j
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    simp only [e]
    rw [← Finset.sum_mul]
  have s4 : ∑ j, ∑ l, ∑ m, (if l = m then f j * g l * h m else 0) =
      (∑ j, f j) * (∑ j, g j * h j) := by
    have e : ∀ j, ∑ l, ∑ m, (if l = m then f j * g l * h m else 0) = f j * ∑ l, g l * h l := by
      intro j
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    simp only [e]
    rw [← Finset.sum_mul]
  have s5 : ∑ j, ∑ l, ∑ m, (if l = m then (if j = l then f j * g l * h m else 0) else 0) =
      ∑ j, f j * g j * h j := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [pt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [s1, s2, s3, s4, s5]

theorem main (q : ℕ) (t : Fin 3 × Fin q → ℂ) (h0 : ∀ i : Fin 3, ∑ j, t (i, j) = 0)
    (h2 : (∑ j, ∑ l, if j = l then 0 else (t (0, j) * t (1, l) + t (0, j) * t (2, l) + t (1, j) * t (2, l))) = 0)
    (h3 : (∑ j, ∑ l, ∑ m, if j = l ∨ j = m ∨ l = m then 0 else t (0, j) * t (1, l) * t (2, m)) = 0)
    (ε : ℂ) : ∑ j, (ε + t (0, j)) * (ε + t (1, j)) * (ε + t (2, j)) = (q : ℂ) * ε ^ 3 := by
  have hS0 := h0 0
  have hS1 := h0 1
  have hS2 := h0 2
  have a01 : ∑ j, ∑ l, (if j = l then 0 else t (0, j) * t (1, l)) =
      (∑ j, t (0, j)) * (∑ l, t (1, l)) - ∑ j, t (0, j) * t (1, j) :=
    pairSum q (fun j => t (0, j)) (fun j => t (1, j))
  have a02 : ∑ j, ∑ l, (if j = l then 0 else t (0, j) * t (2, l)) =
      (∑ j, t (0, j)) * (∑ l, t (2, l)) - ∑ j, t (0, j) * t (2, j) :=
    pairSum q (fun j => t (0, j)) (fun j => t (2, j))
  have a12 : ∑ j, ∑ l, (if j = l then 0 else t (1, j) * t (2, l)) =
      (∑ j, t (1, j)) * (∑ l, t (2, l)) - ∑ j, t (1, j) * t (2, j) :=
    pairSum q (fun j => t (1, j)) (fun j => t (2, j))
  have b : ∑ j, ∑ l, ∑ m, (if j = l ∨ j = m ∨ l = m then 0 else t (0, j) * t (1, l) * t (2, m)) =
      (∑ j, t (0, j)) * (∑ j, t (1, j)) * (∑ j, t (2, j))
        - (∑ j, t (0, j) * t (1, j)) * (∑ j, t (2, j))
        - (∑ j, t (0, j) * t (2, j)) * (∑ j, t (1, j))
        - (∑ j, t (0, j)) * (∑ j, t (1, j) * t (2, j))
        + ∑ j, t (0, j) * t (1, j) * t (2, j) + ∑ j, t (0, j) * t (1, j) * t (2, j) :=
    tripleSum q (fun j => t (0, j)) (fun j => t (1, j)) (fun j => t (2, j))
  have sp : ∀ j l : Fin q, (if j = l then (0 : ℂ) else (t (0, j) * t (1, l) + t (0, j) * t (2, l) + t (1, j) * t (2, l))) =
      (if j = l then 0 else t (0, j) * t (1, l)) + (if j = l then 0 else t (0, j) * t (2, l))
        + (if j = l then 0 else t (1, j) * t (2, l)) := by
    intro j l
    split_ifs <;> simp
  simp only [sp, Finset.sum_add_distrib] at h2
  rw [a01, a02, a12, hS0, hS1, hS2] at h2
  rw [h3, hS0, hS1, hS2] at b
  have e : ∀ j, (ε + t (0, j)) * (ε + t (1, j)) * (ε + t (2, j)) =
      ε ^ 3 + ε ^ 2 * t (0, j) + ε ^ 2 * t (1, j) + ε ^ 2 * t (2, j) + ε * (t (0, j) * t (1, j))
        + ε * (t (0, j) * t (2, j)) + ε * (t (1, j) * t (2, j)) + t (0, j) * t (1, j) * t (2, j) := by
    intro j
    ring
  rw [Finset.sum_congr rfl (fun j _ => e j)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [hS0, hS1, hS2]
  linear_combination (-ε) * h2 - (1 / 2 : ℂ) * b

end PEqualNP.Outside.L_gct_162

theorem PEqualNP.Outside.L_gct_162 : ∀ (q : ℕ) (L : Submodule ℂ (Fin 3 × Fin q → ℂ)), (∀ t ∈ L, (∀ i : Fin 3, ∑ j, t (i, j) = 0) ∧ (∑ j, ∑ l, if j = l then 0 else (t (0, j) * t (1, l) + t (0, j) * t (2, l) + t (1, j) * t (2, l))) = 0 ∧ (∑ j, ∑ l, ∑ m, if j = l ∨ j = m ∨ l = m then 0 else t (0, j) * t (1, l) * t (2, m)) = 0) → ∀ t ∈ L, ∀ ε : ℂ, ∑ j, (ε + t (0, j)) * (ε + t (1, j)) * (ε + t (2, j)) = (q : ℂ) * ε ^ 3 :=
  fun q L hL t ht ε => PEqualNP.Outside.L_gct_162.main q t (hL t ht).1 (hL t ht).2.1 (hL t ht).2.2 ε
