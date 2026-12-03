import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135347_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135347_aux

theorem PEqualNP.Outside.L_meta_135347 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (375774827693406936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135347_aux.witness (by decide +kernel)
