import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58191

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  { gates := [
    ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.and, [0, 3]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [3, 9]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [2, 11]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.and, [2, 11]⟩,
    ⟨GateOp.or, [6, 15]⟩,
    ⟨GateOp.not, [16]⟩,
    ⟨GateOp.and, [14, 17]⟩
    ],
    output := 18 }

lemma fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp [witness] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma eval_ok : ∀ i j : Fin 6, witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6508220 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58191

theorem PEqualNP.Outside.L_meta_58191 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6508220 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_58191.witness, PEqualNP.Outside.L_meta_58191.fanInTwo, by decide, PEqualNP.Outside.L_meta_58191.eval_ok⟩
