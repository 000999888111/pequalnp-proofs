import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_58086
open PEqualNP.CircuitLowerBounds
def c1 : Circuit where
  gates := [
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.and, [2, 7]⟩,
    ⟨GateOp.and, [1, 8]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [0, 11]⟩,
    ⟨GateOp.or, [6, 12]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.or, [0, 14]⟩,
    ⟨GateOp.and, [11, 16]⟩,
    ⟨GateOp.or, [15, 17]⟩]
  output := 18
theorem fan : PEqualNP.MetaComplexity.FanInTwo c1 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, c1]
theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4312634 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨c1, fan, by decide, by decide +kernel⟩
end PEqualNP.Outside.L_meta_58086
theorem PEqualNP.Outside.L_meta_58086 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4312634 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_58086.main
