import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_58093
open PEqualNP.CircuitLowerBounds
def c1 : Circuit where
  gates := [
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.or, [2, 7]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.or, [0, 9]⟩,
    ⟨GateOp.or, [3, 10]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.and, [11, 12]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.and, [13, 15]⟩]
  output := 16
theorem fan : PEqualNP.MetaComplexity.FanInTwo c1 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, c1]
theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4344501 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨c1, fan, by decide, by decide +kernel⟩
end PEqualNP.Outside.L_meta_58093
theorem PEqualNP.Outside.L_meta_58093 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4344501 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_58093.main
