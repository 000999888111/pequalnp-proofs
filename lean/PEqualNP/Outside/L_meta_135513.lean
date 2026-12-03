import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135513_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [12, 2]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_135513_aux

theorem PEqualNP.Outside.L_meta_135513 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148614660569230588 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135513_aux.witness (by decide +kernel)
