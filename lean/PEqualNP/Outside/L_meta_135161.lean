import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135161_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135161_aux

theorem PEqualNP.Outside.L_meta_135161 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1081164150510387438 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135161_aux.witness (by decide +kernel)
