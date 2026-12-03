import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135265_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [12, 5]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [14, 1]⟩,
    ⟨.or, [15, 9]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135265_aux

theorem PEqualNP.Outside.L_meta_135265 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757448238467360938 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135265_aux.witness (by decide +kernel)
