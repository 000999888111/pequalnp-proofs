import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54932

open PEqualNP.CircuitLowerBounds

def c1 : Circuit where
  gates := [
    ⟨GateOp.and, [4, 2]⟩,
    ⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.and, [8, 7]⟩,
    ⟨GateOp.or, [5, 9]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [12, 11]⟩]
  output := 13

theorem fan : PEqualNP.MetaComplexity.FanInTwo c1 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, c1]

theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (50845 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨c1, fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_54932

theorem PEqualNP.Outside.L_meta_54932 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (50845 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_54932.main
