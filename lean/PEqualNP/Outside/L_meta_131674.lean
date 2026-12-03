import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131674_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.and, [6, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131674_aux

theorem PEqualNP.Outside.L_meta_131674 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1069396000848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131674_aux.witness (by decide +kernel)
