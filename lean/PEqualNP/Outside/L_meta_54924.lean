import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54924

open PEqualNP.CircuitLowerBounds

def c1 : Circuit where
  gates := [
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.not, [11]⟩,
    ⟨GateOp.and, [2, 13]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [9, 15]⟩]
  output := 16

theorem fan : PEqualNP.MetaComplexity.FanInTwo c1 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, c1]

theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (50730 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨c1, fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_54924

theorem PEqualNP.Outside.L_meta_54924 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (50730 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_54924.main
