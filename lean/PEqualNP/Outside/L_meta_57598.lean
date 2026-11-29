import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_57598
open PEqualNP.CircuitLowerBounds
def c1 : Circuit where
  gates := [
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [4, 7]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.and, [9, 10]⟩,
    ⟨GateOp.or, [0, 11]⟩,
    ⟨GateOp.not, [12]⟩,
    ⟨GateOp.or, [10, 13]⟩,
    ⟨GateOp.or, [0, 13]⟩,
    ⟨GateOp.or, [1, 14]⟩,
    ⟨GateOp.and, [15, 16]⟩]
  output := 17
theorem fan : PEqualNP.MetaComplexity.FanInTwo c1 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, c1]
theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270550950 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨c1, fan, by decide, by decide +kernel⟩
end PEqualNP.Outside.L_meta_57598
theorem PEqualNP.Outside.L_meta_57598 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270550950 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_57598.main
