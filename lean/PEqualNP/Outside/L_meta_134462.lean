import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134462_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [6, 15]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_134462_aux

theorem PEqualNP.Outside.L_meta_134462 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967265239006335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134462_aux.witness (by decide +kernel)
