import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135310_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [15, 0]⟩,
    ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_135310_aux

theorem PEqualNP.Outside.L_meta_135310 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12289403716989911168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135310_aux.witness (by decide +kernel)
