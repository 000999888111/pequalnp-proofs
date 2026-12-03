import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131806_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131806_aux

theorem PEqualNP.Outside.L_meta_131806 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13489744561583816692 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131806_aux.witness (by decide +kernel)
