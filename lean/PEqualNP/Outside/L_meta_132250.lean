import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132250_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.and, [14, 7]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132250_aux

theorem PEqualNP.Outside.L_meta_132250 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10016251127487550032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132250_aux.witness (by decide +kernel)
