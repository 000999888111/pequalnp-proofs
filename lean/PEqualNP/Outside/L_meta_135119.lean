import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135119_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135119_aux

theorem PEqualNP.Outside.L_meta_135119 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443893409224524559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135119_aux.witness (by decide +kernel)
