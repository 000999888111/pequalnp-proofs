import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134492_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_134492_aux

theorem PEqualNP.Outside.L_meta_134492 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1519189989138497728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134492_aux.witness (by decide +kernel)
