import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135272_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.and, [11, 4]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [11, 0]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135272_aux

theorem PEqualNP.Outside.L_meta_135272 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084522861939060864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135272_aux.witness (by decide +kernel)
