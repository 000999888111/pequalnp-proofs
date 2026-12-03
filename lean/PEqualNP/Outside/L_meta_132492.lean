import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132492_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132492_aux

theorem PEqualNP.Outside.L_meta_132492 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229673818332893056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132492_aux.witness (by decide +kernel)
