import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132459_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132459_aux

theorem PEqualNP.Outside.L_meta_132459 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13776665212057848836 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132459_aux.witness (by decide +kernel)
