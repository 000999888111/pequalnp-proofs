import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132236_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 7]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132236_aux

theorem PEqualNP.Outside.L_meta_132236 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12144423322624525059 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132236_aux.witness (by decide +kernel)
