import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_22388_aux

theorem drift (p : Nat → Rat) (d : Rat) (a w : Nat)
    (step : ∀ j, j + 1 < w → (-d) ≤ p (a + j + 1) - p (a + j) ∧ p (a + j + 1) - p (a + j) ≤ d) :
    ∀ j, j < w → (-((j : Rat) * d) ≤ p (a + j) - p a ∧ p (a + j) - p a ≤ (j : Rat) * d) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have previous := ih (by omega)
    have current := step k hk
    have index_eq : a + (k + 1) = a + k + 1 := by omega
    rw [index_eq]
    push_cast
    constructor <;> nlinarith [previous.1, previous.2, current.1, current.2]

theorem sumBound (p : Nat → Rat) (d : Rat) (a w : Nat)
    (drifts : ∀ j, j < w → (-((j : Rat) * d) ≤ p (a + j) - p a ∧ p (a + j) - p a ≤ (j : Rat) * d)) :
    ∀ m, m ≤ w →
      (-((m : Rat) * ((m : Rat) - 1) * d) ≤ 2 * (((List.range m).map (fun j => p (a + j))).sum - (m : Rat) * p a) ∧
       2 * (((List.range m).map (fun j => p (a + j))).sum - (m : Rat) * p a) ≤ (m : Rat) * ((m : Rat) - 1) * d) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have previous := ih (by omega)
    have current := drifts k (by omega)
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    push_cast
    constructor <;> nlinarith [previous.1, previous.2, current.1, current.2]

end PEqualNP.Outside.L_lib_22388_aux

open PEqualNP.Outside.L_lib_22388_aux in
theorem PEqualNP.Outside.L_lib_22388 : (∀ (p : Nat → Rat) (d : Rat) (a w : Nat),
  (∀ j, j+1 < w →
    let h := p (a+j+1) - p (a+j)
    ((-d) ≤ h ∧ h ≤ d)) →
  let total := ((List.range w).map (fun j => p (a+j))).sum
  let error := total - (w : Rat) * p a
  let bound := (w : Rat) * ((w : Rat)-1) * d
  ((-bound) ≤ 2*error ∧ 2*error ≤ bound)) := by
  intro p d a w step
  dsimp only at step ⊢
  exact sumBound p d a w (drift p d a w step) w le_rfl
