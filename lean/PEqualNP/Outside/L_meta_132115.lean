import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132115_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.and, [12, 4]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_132115_aux

theorem PEqualNP.Outside.L_meta_132115 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18080539262119448575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132115_aux.witness (by decide +kernel)
