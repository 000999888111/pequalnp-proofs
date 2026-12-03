import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135174_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.and, [5, 14]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_135174_aux

theorem PEqualNP.Outside.L_meta_135174 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12613174812269608840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135174_aux.witness (by decide +kernel)
