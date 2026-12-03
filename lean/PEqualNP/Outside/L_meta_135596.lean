import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135596_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.and, [13, 7]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135596_aux

theorem PEqualNP.Outside.L_meta_135596 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10196305139636174590 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135596_aux.witness (by decide +kernel)
