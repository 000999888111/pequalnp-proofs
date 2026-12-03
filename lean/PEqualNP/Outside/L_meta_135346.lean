import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135346_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.or, [7, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135346_aux

theorem PEqualNP.Outside.L_meta_135346 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4215152004163043392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135346_aux.witness (by decide +kernel)
