import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_55632
open PEqualNP.CircuitLowerBounds
def c1 : Circuit where
  gates := [
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [5, 9]⟩,
    ⟨GateOp.or, [6, 11]⟩,
    ⟨GateOp.not, [12]⟩,
    ⟨GateOp.and, [10, 13]⟩]
  output := 14
theorem fan : PEqualNP.MetaComplexity.FanInTwo c1 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, c1]
theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6374559 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨c1, fan, by decide, by decide +kernel⟩
end PEqualNP.Outside.L_meta_55632
theorem PEqualNP.Outside.L_meta_55632 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6374559 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_55632.main
