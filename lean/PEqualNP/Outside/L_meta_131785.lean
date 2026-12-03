import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131785_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131785_aux

theorem PEqualNP.Outside.L_meta_131785 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18206004601785202873 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131785_aux.witness (by decide +kernel)
