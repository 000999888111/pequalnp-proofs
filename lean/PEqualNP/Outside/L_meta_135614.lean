import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135614_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_135614_aux

theorem PEqualNP.Outside.L_meta_135614 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (427354807648273476 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135614_aux.witness (by decide +kernel)
