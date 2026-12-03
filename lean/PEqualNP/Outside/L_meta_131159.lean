import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131159_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [11, 0]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.or, [15, 0]⟩,
    ⟨.and, [16, 14]⟩,
    ⟨.and, [17, 9]⟩], 18⟩

end PEqualNP.Outside.L_meta_131159_aux

theorem PEqualNP.Outside.L_meta_131159 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5642710090273710304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131159_aux.witness (by decide +kernel)
