import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7565


end PEqualNP.Outside.L_lib_7565

theorem PEqualNP.Outside.L_lib_7565 : (∀ (r : ℕ) (U : Fin 4 → Fin r → ℚ),
  (∀ u : Fin 4, (Finset.univ : Finset (Fin r)).sum (fun k => (U u k) ^ 2) = 1) →
  let ip : Fin 4 → Fin 4 → ℚ := fun u v =>
    (Finset.univ : Finset (Fin r)).sum (fun k => U u k * U v k);
  let exc : Fin 4 → Fin 4 → ℚ := fun u v => ip u v + (1 : ℚ) / 2;
  let sumExc : ℚ := (Finset.univ : Finset (Fin 4)).sum (fun u =>
    ((Finset.univ : Finset (Fin 4)).erase u).sum (fun v => exc u v));
  let sumHingeSq : ℚ := (Finset.univ : Finset (Fin 4)).sum (fun u =>
    ((Finset.univ : Finset (Fin 4)).erase u).sum (fun v => (max (0 : ℚ) (exc u v)) ^ 2));
  sumExc = (Finset.univ : Finset (Fin r)).sum (fun k =>
      ((Finset.univ : Finset (Fin 4)).sum (fun u => U u k)) ^ 2) + 2 ∧
  (2 : ℚ) ≤ sumExc ∧
  (1 : ℚ) / 3 ≤ sumHingeSq) := by
  intro r U hU ip exc sumExc sumHingeSq
  have hipuu : ∀ u, ip u u = 1 := fun u => by
    rw [← hU u]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hinner : ∀ u, ((Finset.univ : Finset (Fin 4)).erase u).sum (fun v => exc u v) =
      (Finset.univ.sum fun v => ip u v) + 1 / 2 := by
    intro u
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ u)]
    simp only [exc]
    rw [Finset.sum_add_distrib, hipuu]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hsq : ∀ k, (Finset.univ.sum fun u : Fin 4 => U u k) ^ 2 =
      Finset.univ.sum fun u : Fin 4 => Finset.univ.sum fun v : Fin 4 => U u k * U v k := fun k => by
    rw [sq, Finset.sum_mul_sum]
  have hS : (Finset.univ.sum fun u : Fin 4 => Finset.univ.sum fun v : Fin 4 => ip u v) =
      Finset.univ.sum fun k : Fin r => (Finset.univ.sum fun u : Fin 4 => U u k) ^ 2 := by
    simp only [hsq, ip]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r)))]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_comm]
  have h1 : sumExc = (Finset.univ.sum fun k : Fin r => (Finset.univ.sum fun u : Fin 4 => U u k) ^ 2) + 2 := by
    simp only [sumExc]
    rw [Finset.sum_congr rfl (fun u _ => hinner u), Finset.sum_add_distrib, hS]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h2 : (2 : ℚ) ≤ sumExc := by
    rw [h1]
    have := Finset.sum_nonneg (fun (k : Fin r) (_ : k ∈ Finset.univ) => sq_nonneg (Finset.univ.sum fun u : Fin 4 => U u k))
    linarith
  have hterm : ∀ u v, (1 / 3 : ℚ) * exc u v - 1 / 36 ≤ (max (0 : ℚ) (exc u v)) ^ 2 := by
    intro u v
    have := le_max_right (0 : ℚ) (exc u v)
    nlinarith [sq_nonneg (max (0 : ℚ) (exc u v) - 1 / 6)]
  have h3 : (Finset.univ : Finset (Fin 4)).sum (fun u =>
      ((Finset.univ : Finset (Fin 4)).erase u).sum (fun v => (1 / 3 : ℚ) * exc u v - 1 / 36)) ≤ sumHingeSq :=
    Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => hterm u v))
  have e : (Finset.univ : Finset (Fin 4)).sum (fun u =>
      ((Finset.univ : Finset (Fin 4)).erase u).sum (fun v => (1 / 3 : ℚ) * exc u v - 1 / 36)) =
      (1 / 3 : ℚ) * sumExc - 1 / 3 := by
    simp only [sumExc, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  refine ⟨h1, h2, ?_⟩
  linarith
