import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135300_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.and, [11, 5]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_135300_aux

theorem PEqualNP.Outside.L_meta_135300 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17308271762507759651 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135300_aux.witness (by decide +kernel)
