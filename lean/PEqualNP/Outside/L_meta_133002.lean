import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133002_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.and, [2, 14]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133002_aux

theorem PEqualNP.Outside.L_meta_133002 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446726507241730085 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133002_aux.witness (by decide +kernel)
