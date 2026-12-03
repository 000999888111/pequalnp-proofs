import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135568_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.not, [2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135568_aux

theorem PEqualNP.Outside.L_meta_135568 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12609671022220434940 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135568_aux.witness (by decide +kernel)
