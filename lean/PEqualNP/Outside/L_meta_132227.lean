import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132227_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [14, 10]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132227_aux

theorem PEqualNP.Outside.L_meta_132227 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18161891400550069026 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132227_aux.witness (by decide +kernel)
