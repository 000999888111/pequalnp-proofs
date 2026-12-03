import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132435_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.or, [14, 10]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [13, 9]⟩,
    ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132435_aux

theorem PEqualNP.Outside.L_meta_132435 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4334780784918456552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132435_aux.witness (by decide +kernel)
