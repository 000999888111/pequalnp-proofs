import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7560_aux

theorem orbit (a b : Fin 3) : (∑ k : Fin 3, if a + k = b then (2 : ℕ) else 1) = 4 := by
  revert a b; decide

theorem pair (n : ℕ) (u v : Fin n) (h : v ≠ u) :
    3 * ∑ f : Fin n → Fin 3, (if f u = f v then (2 : ℕ) else 1) = 4 * 3 ^ n := by
  have hs : ∀ k : Fin 3, ∑ f : Fin n → Fin 3, (if f u + k = f v then (2 : ℕ) else 1)
      = ∑ f : Fin n → Fin 3, (if f u = f v then (2 : ℕ) else 1) := by
    intro k
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single u k : Fin n → Fin 3))
      (fun f : Fin n → Fin 3 => if f u = f v then (2 : ℕ) else 1)]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp [Pi.single_eq_of_ne h]
  calc 3 * ∑ f : Fin n → Fin 3, (if f u = f v then (2 : ℕ) else 1)
      = ∑ k : Fin 3, ∑ f : Fin n → Fin 3, (if f u + k = f v then (2 : ℕ) else 1) := by
        simp [hs]
    _ = ∑ f : Fin n → Fin 3, ∑ k : Fin 3, (if f u + k = f v then (2 : ℕ) else 1) := Finset.sum_comm
    _ = ∑ _f : Fin n → Fin 3, 4 := Finset.sum_congr rfl fun f _ => orbit _ _
    _ = 4 * 3 ^ n := by simp [mul_comm]

end PEqualNP.Outside.L_lib_7560_aux

theorem PEqualNP.Outside.L_lib_7560 : (∀ (n : ℕ) (N : Fin n → Finset (Fin n)),
  (∀ v, v ∉ N v) →
  let degSum : ℕ := (Finset.univ : Finset (Fin n)).sum (fun u => (N u).card);
  let sameEdges : (Fin n → Fin 3) → ℕ := fun forb =>
    (Finset.univ : Finset (Fin n)).sum (fun u =>
      ((N u).filter (fun v => forb v = forb u)).card);
  let totalImp : (Fin n → Fin 3) → ℕ := fun forb =>
    (Finset.univ : Finset (Fin n)).sum (fun u =>
      (N u).sum (fun v => if forb u = forb v then (2 : ℕ) else (1 : ℕ)));
  (∀ forb : Fin n → Fin 3, totalImp forb = degSum + sameEdges forb) ∧
  3 * (Finset.univ : Finset (Fin n → Fin 3)).sum totalImp = 4 * 3 ^ n * degSum) := by
  intro n N hN degSum sameEdges totalImp
  refine ⟨fun forb => ?_, ?_⟩
  · simp only [totalImp, degSum, sameEdges]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : forb u = forb v
    · simp [h]
    · have h' : ¬ forb v = forb u := fun e => h e.symm
      simp [h, h']
  · simp only [totalImp, degSum]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_congr rfl
      (fun v hv => PEqualNP.Outside.L_lib_7560_aux.pair n u v (by intro e; subst e; exact hN _ hv))]
    simp [mul_comm]
