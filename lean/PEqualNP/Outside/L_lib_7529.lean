import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7529

theorem triv : True := trivial

end PEqualNP.Outside.L_lib_7529

theorem PEqualNP.Outside.L_lib_7529 : (let N : Fin 4 → Finset (Fin 4) :=
  ![({1, 2, 3} : Finset (Fin 4)), {0}, {0}, {0}]
let colour : Fin 4 → Fin 3 := ![2, 0, 0, 0]
let x : Fin 4 → ℤ := fun v => if colour v = 0 then 2 else -1
let y : Fin 4 → ℤ := fun v =>
  if colour v = 0 then 0 else if colour v = 1 then 1 else -1
let op : (Fin 4 → ℤ) → Fin 4 → ℤ := fun f v =>
  2 * (N v).sum f + ((N v).card : ℤ) * f v
let imbalance : Fin 4 → ℤ := fun v =>
  (((N v).filter (fun w => colour w = colour v + 1)).card : ℤ) -
  (((N v).filter (fun w => colour w = colour v + 2)).card : ℤ)
let energy : ℤ := (Finset.univ : Finset (Fin 4)).sum
  (fun v => (op x v) ^ 2 + 3 * (op y v) ^ 2)
let squared : ℤ := (Finset.univ : Finset (Fin 4)).sum (fun v => (imbalance v) ^ 2)
(∀ v, v ∉ N v) ∧
(∀ v w, w ∈ N v ↔ v ∈ N w) ∧
(∀ v w, w ∈ N v → colour w ≠ colour v) ∧
(∀ v, (N v).card % 2 = 1) ∧
(∀ v, (op x v, op y v, imbalance v) =
  (![(9, -3, 3), (0, -2, -1), (0, -2, -1), (0, -2, -1)] : Fin 4 → ℤ × ℤ × ℤ) v) ∧
squared = 12 ∧ energy = 144 ∧ energy = 12 * squared ∧ 12 * (4 : ℤ) < energy) := by
  decide +kernel
