import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133164_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133164_aux

theorem PEqualNP.Outside.L_meta_133164 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835199900514165667 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133164_aux.witness (by decide +kernel)
