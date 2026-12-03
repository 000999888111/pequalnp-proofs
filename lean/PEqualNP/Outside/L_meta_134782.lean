import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_134782.Helpers

open PEqualNP.CircuitLowerBounds

-- one explicit AND/OR/NOT circuit with a single NOT gate (exact SAT synthesis, family six_not_upper)
def circuit : Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.not, [8]⟩, ⟨.and, [12, 11]⟩], 13⟩

end PEqualNP.Outside.L_meta_134782.Helpers

theorem PEqualNP.Outside.L_meta_134782 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 9 ∧
  ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (9223230202002210816 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  refine ⟨PEqualNP.Outside.L_meta_134782.Helpers.circuit, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_134782.Helpers.circuit]
