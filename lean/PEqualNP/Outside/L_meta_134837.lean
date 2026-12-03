import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134837_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134837_aux

theorem PEqualNP.Outside.L_meta_134837 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16864549451612536927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134837_aux.witness (by decide +kernel)
