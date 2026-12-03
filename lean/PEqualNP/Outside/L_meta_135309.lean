import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135309_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135309_aux

theorem PEqualNP.Outside.L_meta_135309 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13403022604777945851 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135309_aux.witness (by decide +kernel)
