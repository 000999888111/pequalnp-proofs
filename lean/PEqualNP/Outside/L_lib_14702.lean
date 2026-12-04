import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14702 : (∀ (n m : ℕ) (pi : Fin n → Fin m) (pot : Fin n → ZMod 3)
  (w : Fin n → Fin n → ZMod 3) (cq : Fin m → ZMod 3),
  let c : Fin n → ZMod 3 := fun u => cq (pi u) + pot u;
  let wq : Fin n → Fin n → ZMod 3 := fun u v => pot v - pot u + w u v;
  (∀ u v : Fin n, c v - c u + w u v = cq (pi v) - cq (pi u) + wq u v) ∧
  (∀ u v : Fin n, pi u = pi v → (c v - c u + w u v = 0 ↔ wq u v = 0)) ∧
  (∀ u v : Fin n, cq (pi v) - cq (pi u) + wq u v ≠ 0 → c v - c u + w u v ≠ 0)) := by
  intro n m pi pot w cq
  dsimp only
  have key : ∀ u v : Fin n, cq (pi v) + pot v - (cq (pi u) + pot u) + w u v = cq (pi v) - cq (pi u) + (pot v - pot u + w u v) := by
    intro u v
    ring
  refine ⟨key, ?_, ?_⟩
  · intro u v h
    rw [key u v, h, sub_self, zero_add]
  · intro u v hne heq
    exact hne ((key u v).symm.trans heq)
