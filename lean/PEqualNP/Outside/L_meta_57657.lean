import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57657

open PEqualNP.CircuitLowerBounds

def c1 : Circuit where
  gates := [
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.and, [3, 6]⟩,
    ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.and, [5, 8]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.and, [4, 12]⟩,
    ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.not, [15]⟩,
    ⟨GateOp.or, [11, 16]⟩]
  output := 17

theorem fan : PEqualNP.MetaComplexity.FanInTwo c1 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, c1]

theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682287 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨c1, fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_57657

theorem PEqualNP.Outside.L_meta_57657 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682287 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_57657.main
