import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132534_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132534_aux

theorem PEqualNP.Outside.L_meta_132534 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1032461554311557360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132534_aux.witness (by decide +kernel)
