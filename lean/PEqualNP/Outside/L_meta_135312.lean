import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135312_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.not, [16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135312_aux

theorem PEqualNP.Outside.L_meta_135312 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446688883363399939 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135312_aux.witness (by decide +kernel)
