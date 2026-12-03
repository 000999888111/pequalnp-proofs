import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134489_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.or, [3, 3]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.or, [15, 4]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_134489_aux

theorem PEqualNP.Outside.L_meta_134489 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433139275189911586 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134489_aux.witness (by decide +kernel)
