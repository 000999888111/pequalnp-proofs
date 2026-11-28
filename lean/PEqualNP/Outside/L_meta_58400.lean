import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58400

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  { gates := [
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [1, 9]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.or, [10, 13]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [0, 11]⟩,
    ⟨GateOp.or, [12, 16]⟩,
    ⟨GateOp.not, [17]⟩,
    ⟨GateOp.or, [14, 18]⟩
    ],
    output := 19 }

lemma fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp [witness] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma eval_ok : ∀ i j : Fin 6, witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114856 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58400

theorem PEqualNP.Outside.L_meta_58400 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114856 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_58400.witness, PEqualNP.Outside.L_meta_58400.fanInTwo, by decide, PEqualNP.Outside.L_meta_58400.eval_ok⟩
