import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133997_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133997_aux

theorem PEqualNP.Outside.L_meta_133997 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8574421578098168832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133997_aux.witness (by decide +kernel)
