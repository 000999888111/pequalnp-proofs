import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135217_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135217_aux

theorem PEqualNP.Outside.L_meta_135217 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15996739630791365043 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135217_aux.witness (by decide +kernel)
