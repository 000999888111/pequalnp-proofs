import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133059_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [11, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [13, 7]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [16, 12]⟩], 17⟩

end PEqualNP.Outside.L_meta_133059_aux

theorem PEqualNP.Outside.L_meta_133059 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11596945995815980782 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133059_aux.witness (by decide +kernel)
