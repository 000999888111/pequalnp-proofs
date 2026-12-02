import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7398

end PEqualNP.Outside.L_lib_7398

open PEqualNP.Outside.L_lib_7398 in
theorem PEqualNP.Outside.L_lib_7398 :
    ∀ (n m : ℕ) (src dst : Fin m → Fin n) (z : Fin m → ℤ),
      (∀ v : Fin n, (3 : ℤ) ∣
        (Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
          (if src e = v then z e else (0 : ℤ)) - (if dst e = v then z e else (0 : ℤ)))) →
      ¬ ((2 : ℤ) ∣ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e)) →
      ∀ (c : Fin n → ℤ) (s : Fin m → ℤ),
        (∀ e : Fin m, s e = (1 : ℤ) ∨ s e = (-1 : ℤ)) →
        (∀ e : Fin m, (3 : ℤ) ∣ (s e - (c (src e) - c (dst e)))) →
        let dot : ℤ := (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e * s e)
        (3 : ℤ) ∣ dot ∧ ¬ ((2 : ℤ) ∣ dot) ∧
        (∀ t : ℕ, (9 : ℤ) ^ t ≤ dot ^ (2 * t)) := by
  intro n m src dst z hdiv hodd c s hs hcs dot
  have key : (Finset.univ : Finset (Fin m)).sum (fun e => z e * (c (src e) - c (dst e))) =
      (Finset.univ : Finset (Fin n)).sum (fun v => c v *
        (Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
          (if src e = v then z e else (0 : ℤ)) - (if dst e = v then z e else (0 : ℤ)))) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    ring
  have hsplit : dot = (Finset.univ : Finset (Fin m)).sum (fun e => z e * (s e - (c (src e) - c (dst e))))
      + (Finset.univ : Finset (Fin m)).sum (fun e => z e * (c (src e) - c (dst e))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    ring
  have h3 : (3 : ℤ) ∣ dot := by
    rw [hsplit, key]
    refine dvd_add (Finset.dvd_sum (fun e _ => Dvd.dvd.mul_left (hcs e) _))
      (Finset.dvd_sum (fun v _ => Dvd.dvd.mul_left (hdiv v) _))
  have hpar : dot = (Finset.univ : Finset (Fin m)).sum (fun e => z e * (s e - 1))
      + (Finset.univ : Finset (Fin m)).sum (fun e => z e) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    ring
  have h2 : ¬ ((2 : ℤ) ∣ dot) := by
    intro h
    apply hodd
    have hA : (2 : ℤ) ∣ (Finset.univ : Finset (Fin m)).sum (fun e => z e * (s e - 1)) := by
      refine Finset.dvd_sum (fun e _ => ?_)
      rcases hs e with h1 | h1
      · rw [h1]; simp
      · rw [h1]; exact Dvd.dvd.mul_left ⟨-1, by norm_num⟩ _
    have := (dvd_add_right hA).mp (hpar ▸ h)
    exact this
  refine ⟨h3, h2, fun t => ?_⟩
  obtain ⟨k, hk⟩ := h3
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply h2
    rw [hk]; simp
  have hk2 : (1 : ℤ) ≤ k ^ 2 := by
    have : 0 < k ^ 2 := by positivity
    omega
  have h9 : (9 : ℤ) ≤ dot ^ 2 := by
    rw [hk]; nlinarith
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) h9 t
