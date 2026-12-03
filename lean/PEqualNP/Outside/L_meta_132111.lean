import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132111_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132111_aux

theorem PEqualNP.Outside.L_meta_132111 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14685041840168681231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132111_aux.witness (by decide +kernel)
