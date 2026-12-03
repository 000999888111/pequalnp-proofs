import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131692_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [13, 8]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.or, [3, 14]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_131692_aux

theorem PEqualNP.Outside.L_meta_131692 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14631183966796480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131692_aux.witness (by decide +kernel)
