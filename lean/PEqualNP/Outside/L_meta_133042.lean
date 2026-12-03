import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133042_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133042_aux

theorem PEqualNP.Outside.L_meta_133042 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16339271381824766047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133042_aux.witness (by decide +kernel)
