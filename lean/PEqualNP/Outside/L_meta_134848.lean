import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134848_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134848_aux

theorem PEqualNP.Outside.L_meta_134848 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17699362593879149583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134848_aux.witness (by decide +kernel)
