import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135515_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.or, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_135515_aux

theorem PEqualNP.Outside.L_meta_135515 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12158311621956931343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135515_aux.witness (by decide +kernel)
