import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58284

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  { gates := [
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.or, [2, 6]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.or, [4, 12]⟩,
    ⟨GateOp.or, [0, 12]⟩,
    ⟨GateOp.or, [5, 10]⟩,
    ⟨GateOp.or, [1, 15]⟩,
    ⟨GateOp.not, [16]⟩,
    ⟨GateOp.or, [14, 17]⟩
    ],
    output := 18 }

lemma fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp [witness] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma eval_ok : ∀ i j : Fin 6, witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699327 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58284

theorem PEqualNP.Outside.L_meta_58284 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699327 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_58284.witness, PEqualNP.Outside.L_meta_58284.fanInTwo, by decide, PEqualNP.Outside.L_meta_58284.eval_ok⟩
