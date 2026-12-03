import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135317_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.not, [2]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [12, 7]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.or, [3, 14]⟩,
    ⟨.or, [4, 15]⟩,
    ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_135317_aux

theorem PEqualNP.Outside.L_meta_135317 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422695044280127239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135317_aux.witness (by decide +kernel)
