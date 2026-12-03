import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135262_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.and, [2, 13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [15, 9]⟩,
    ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_135262_aux

theorem PEqualNP.Outside.L_meta_135262 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365775365719433898 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135262_aux.witness (by decide +kernel)
