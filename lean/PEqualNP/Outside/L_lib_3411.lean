import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.FinRange

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_3411 : (∀ S ∈ (((List.finRange 4).flatMap (fun i => ((List.finRange 4).filter (fun j => decide (i < j))).map (fun j => (i, j)))).toFinset).powerset,
  (∀ e ∈ S, ∀ z ∈ S, e ≠ z → Disjoint ({e.1, e.2} : Finset (Fin 4)) {z.1, z.2}) → S.card = 2 →
  S.sum (fun e => if e = (0, 1) then 5 else if e = (0, 2) then 4 else if e = (1, 3) then 4 else 0) ≤ 8) ∧
  ((({(0, 2), (1, 3)} : Finset (Fin 4 × Fin 4)).sum (fun e => if e = (0, 1) then 5 else if e = (0, 2) then 4 else if e = (1, 3) then 4 else 0)) = 8) := by
  decide +kernel
