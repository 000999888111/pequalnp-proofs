import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_57353
open PEqualNP.CircuitLowerBounds
def c1 : Circuit where
  gates := [
    ⟨GateOp.and, [2, 4]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.or, [1, 9]⟩,
    ⟨GateOp.or, [0, 10]⟩,
    ⟨GateOp.and, [0, 11]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.or, [14, 16]⟩]
  output := 17
theorem fan : PEqualNP.MetaComplexity.FanInTwo c1 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, c1]
theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2197428 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨c1, fan, by decide, by decide +kernel⟩
end PEqualNP.Outside.L_meta_57353
theorem PEqualNP.Outside.L_meta_57353 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2197428 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_57353.main
