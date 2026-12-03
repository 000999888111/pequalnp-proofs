import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133054_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [13, 0]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_133054_aux

theorem PEqualNP.Outside.L_meta_133054 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216739039253496574 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133054_aux.witness (by decide +kernel)
