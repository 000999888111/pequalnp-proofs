import Mathlib.Tactic.FinCases
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_58802

private def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.and, [6, 7]⟩,
    ⟨GateOp.and, [4, 5]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.not, [11]⟩,
    ⟨GateOp.and, [8, 12]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [13, 14]⟩], 15⟩

end PEqualNP.Outside.L_meta_58802

theorem PEqualNP.Outside.L_meta_58802 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      C.size ≤ 14 ∧ ∀ i j : Fin 6,
        C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
          (279104702 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_58802.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_58802.witness]
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
