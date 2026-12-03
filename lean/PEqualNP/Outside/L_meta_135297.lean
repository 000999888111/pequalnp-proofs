import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135297_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [12, 3]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.and, [2, 14]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [15, 11]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135297_aux

theorem PEqualNP.Outside.L_meta_135297 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13272381848179280093 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135297_aux.witness (by decide +kernel)
