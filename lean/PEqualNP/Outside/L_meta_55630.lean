import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_55630
open PEqualNP.CircuitLowerBounds
def c1 : Circuit where
  gates := [
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.or, [0, 9]⟩,
    ⟨GateOp.and, [0, 9]⟩,
    ⟨GateOp.or, [11, 12]⟩,
    ⟨GateOp.or, [10, 13]⟩,
    ⟨GateOp.and, [14, 15]⟩]
  output := 16
theorem fan : PEqualNP.MetaComplexity.FanInTwo c1 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, c1]
theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4427582 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨c1, fan, by decide, by decide +kernel⟩
end PEqualNP.Outside.L_meta_55630
theorem PEqualNP.Outside.L_meta_55630 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4427582 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_55630.main
