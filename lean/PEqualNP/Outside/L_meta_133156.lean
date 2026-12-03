import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133156_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133156_aux

theorem PEqualNP.Outside.L_meta_133156 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835270258929402863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133156_aux.witness (by decide +kernel)
