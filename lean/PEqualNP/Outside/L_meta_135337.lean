import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135337_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135337_aux

theorem PEqualNP.Outside.L_meta_135337 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578669524550154955 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135337_aux.witness (by decide +kernel)
