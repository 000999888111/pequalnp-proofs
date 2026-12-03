import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_134786.Helpers

open PEqualNP.CircuitLowerBounds

-- one explicit AND/OR/NOT circuit with a single NOT gate (exact SAT synthesis, family six_not_upper)
def circuit : Circuit :=
  ⟨[⟨.and, [2, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [5, 12]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [9, 14]⟩], 15⟩

end PEqualNP.Outside.L_meta_134786.Helpers

theorem PEqualNP.Outside.L_meta_134786 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 10 ∧
  ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (18377782339276164096 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  refine ⟨PEqualNP.Outside.L_meta_134786.Helpers.circuit, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_134786.Helpers.circuit]
