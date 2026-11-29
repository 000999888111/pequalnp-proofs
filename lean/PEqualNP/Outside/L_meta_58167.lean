import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_58167
open PEqualNP.CircuitLowerBounds
def c1 : Circuit where
  gates := [
    ⟨GateOp.and, [2, 4]⟩,
    ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [4, 8]⟩,
    ⟨GateOp.or, [5, 9]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [3, 11]⟩,
    ⟨GateOp.or, [2, 12]⟩,
    ⟨GateOp.and, [1, 13]⟩,
    ⟨GateOp.or, [1, 13]⟩,
    ⟨GateOp.or, [8, 14]⟩,
    ⟨GateOp.not, [16]⟩,
    ⟨GateOp.and, [15, 17]⟩]
  output := 18
theorem fan : PEqualNP.MetaComplexity.FanInTwo c1 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, c1]
theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6474942 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨c1, fan, by decide, by decide +kernel⟩
end PEqualNP.Outside.L_meta_58167
theorem PEqualNP.Outside.L_meta_58167 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6474942 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_58167.main
