import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131848_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [12, 9]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_131848_aux

theorem PEqualNP.Outside.L_meta_131848 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389322302187967765 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131848_aux.witness (by decide +kernel)
