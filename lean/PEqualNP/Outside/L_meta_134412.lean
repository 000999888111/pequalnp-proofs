import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134412_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134412_aux

theorem PEqualNP.Outside.L_meta_134412 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4553208996077830144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134412_aux.witness (by decide +kernel)
