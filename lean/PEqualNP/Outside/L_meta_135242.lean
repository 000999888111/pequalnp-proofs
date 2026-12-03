import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135242_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.and, [14, 7]⟩,
    ⟨.or, [15, 13]⟩], 16⟩

end PEqualNP.Outside.L_meta_135242_aux

theorem PEqualNP.Outside.L_meta_135242 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15981269362166264000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135242_aux.witness (by decide +kernel)
