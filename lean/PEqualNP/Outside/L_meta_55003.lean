import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55003

open PEqualNP.CircuitLowerBounds

def c1 : Circuit where
  gates := [
    ⟨GateOp.and, [3, 2]⟩,
    ⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.or, [4, 6]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.or, [3, 9]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [1, 11]⟩,
    ⟨GateOp.and, [13, 12]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.or, [7, 15]⟩]
  output := 16

theorem fan : PEqualNP.MetaComplexity.FanInTwo c1 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, c1]

theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2115509 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨c1, fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_55003

theorem PEqualNP.Outside.L_meta_55003 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2115509 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_55003.main
