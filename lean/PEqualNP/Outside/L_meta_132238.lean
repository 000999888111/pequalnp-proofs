import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132238_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132238_aux

theorem PEqualNP.Outside.L_meta_132238 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (922244688678254760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132238_aux.witness (by decide +kernel)
