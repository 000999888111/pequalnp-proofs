import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135626_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.or, [12, 7]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_135626_aux

theorem PEqualNP.Outside.L_meta_135626 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428776125992741631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135626_aux.witness (by decide +kernel)
