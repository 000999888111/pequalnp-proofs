import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134001_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [12, 0]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134001_aux

theorem PEqualNP.Outside.L_meta_134001 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446368843639267491 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134001_aux.witness (by decide +kernel)
