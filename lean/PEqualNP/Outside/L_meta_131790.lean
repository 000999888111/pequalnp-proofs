import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131790_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131790_aux

theorem PEqualNP.Outside.L_meta_131790 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17364247645903611502 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131790_aux.witness (by decide +kernel)
