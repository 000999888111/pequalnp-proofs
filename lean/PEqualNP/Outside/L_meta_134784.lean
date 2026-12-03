import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_134784.Helpers

open PEqualNP.CircuitLowerBounds

-- one explicit AND/OR/NOT circuit with a single NOT gate (exact SAT synthesis, family six_not_upper)
def circuit : Circuit :=
  ⟨[⟨.and, [0, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [11, 14]⟩], 15⟩

end PEqualNP.Outside.L_meta_134784.Helpers

theorem PEqualNP.Outside.L_meta_134784 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 10 ∧
  ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (1530965759012831274 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  refine ⟨PEqualNP.Outside.L_meta_134784.Helpers.circuit, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_134784.Helpers.circuit]
