import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135077_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [6, 15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [10, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135077_aux

theorem PEqualNP.Outside.L_meta_135077 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18014586156669928363 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135077_aux.witness (by decide +kernel)
